"""Frozen replay, split batches and bounded rewinds."""

from itertools import combinations, product
from unittest.mock import Mock
import unittest

from explore import Frontier, options, replay_paths, read_paths, replay_batches, replay_costs, traverse
from probe import SessionError


def title(extra=False):
    buttons = ["5(896,410,1120,456)", "8(952,464,1072,510)",
               "11(864,518,1160,564)" if extra else "6(912,518,1104,564)"]
    return dict(kind="title", buttons=buttons, count=len(buttons))


def menu():
    return dict(scene=1, line=2, pc=3, kind="menu", count=3,
                options=[dict(enabled=e, text=str(i)) for i, e in enumerate((True, False, True))])


class Machine:
    def __init__(self):
        self.path = b""
        self.current = self.path
        self.saved = []
        self.peak = self.steps = 0

    def advance(self, action):
        self.steps += 1
        self.path += bytes([action])
        self.current = self.path
        return self.path

    def checkpoint(self, command):
        if command == "save":
            self.saved.append(self.path)
            self.peak = max(self.peak, len(self.saved))
        elif command == "drop":
            self.saved.pop()
        else:
            assert command == "restore"
            self.current = self.path = self.saved[-1]


class ExplorerTests(unittest.TestCase):
    def test_path_files_cannot_claim_novel_or_disabled_actions_as_replays(self):
        f = Frontier()
        f.add(b"", title())
        f.add(b"\1", menu())
        file = Mock()
        file.read_text.return_value = "01\n0101\n0101\n"
        requested = read_paths(file)
        self.assertEqual(requested, [b"\1", b"\1\1"])
        with self.assertRaisesRegex(SessionError, "Unknown replay history"):
            replay_paths(requested, f)
        f.add(b"\1\1", title())
        self.assertEqual(replay_paths(requested, f), requested)
        with self.assertRaises(SessionError):
            replay_paths([b"\1\2"], f)
        self.assertEqual(options(title(True)), (1, 3))
        with self.assertRaisesRegex(SessionError, "complete frozen"):
            Frontier().load(Mock(), Mock(), paths={b""})

    def test_reject_unfounded_history_changes_and_disabled_actions(self):
        f = Frontier()
        f.add(b"", title())
        f.add(b"\1", menu())
        for p in (b"\1", b"\1\2", b"\3", b"\1\1\1"):
            with self.subTest(p=p), self.assertRaises(SessionError):
                f.add(p, title(True))
        with self.assertRaises(SessionError):
            options(dict(kind="title", buttons=["8(0,0,1,1)"]))

    def test_every_path_replayed_even_when_checkpoint_stack_is_full(self):
        paths = [bytes(p) for n in (0, 1, 3, 5) for p in product((1, 2, 3), repeat=n)]
        expected = {p[:i] for p in paths for i in range(len(p)+1)}
        for slots in (1, 2, 4, 5):
            for jobs in (1, 4):
                visited = set()

                def record(path, evidence):
                    self.assertEqual(path, evidence)
                    visited.add(path)

                for batch in replay_batches(paths, jobs, {p: len(p)+1 for p in expected}):
                    machine = Machine()
                    traverse(machine, batch, record, slots)
                    self.assertFalse(machine.saved)
                    self.assertLessEqual(machine.peak, slots)
                    if slots == 5 and jobs == 1:
                        self.assertEqual(machine.steps, len(expected)-1)
                self.assertEqual(expected, visited)

    def test_one_slot_is_enough_for_a_long_route_with_single_step_forks(self):
        paths = [b"\1"*n+b"\2" for n in range(70)]
        paths.append(b"\1"*70)
        machine = Machine()
        visited = []
        traverse(machine, paths, lambda p, _: visited.append(p), slots=1)
        self.assertTrue(set(paths).issubset(visited))
        self.assertEqual(machine.steps, 140)
        self.assertEqual(machine.peak, 1)

    def test_replay_costs_include_startup_and_charge_each_shared_prefix_once_per_worker(self):
        journal = Mock()
        weights = {b"":3, b"a":40, b"ab":1, b"ac":5, b"ad":4, b"b":1, b"bc":2, b"bd":86, b"c":12}
        journal.db.execute.return_value = [(p, t/1000) for p,t in weights.items()]
        costs = replay_costs(journal)
        self.assertEqual(costs[b"ac"], 48)
        self.assertEqual(replay_batches([], 2, costs), [])
        paths = sorted(weights)

        def cost(group):
            return sum(t for p,t in weights.items() if any(q.startswith(p) for q in group))

        for count in range(1, len(paths)+1):
            groups = replay_batches(paths[::-1]+paths, count, costs)
            self.assertEqual(sum(groups, []), paths)
            self.assertLessEqual(len(groups), count)
            self.assertTrue(all(groups))
            best = min(max(cost(paths[i:j]) for i,j in zip((0,)+cut, cut+(len(paths),)))
                       for cut in combinations(range(1,len(paths)), count-1))
            self.assertEqual(max(map(cost, groups)), best)


if __name__ == "__main__":
    unittest.main()
