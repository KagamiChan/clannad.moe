"""Synthesize framed school-to-title certificates from the compiled program.

Run python -B tools/segment_search.py from a checkout with Python 3.10+
and Lake. The search omits backward CFG edges; an exhausted slice is a
search failure. Only Lean certifies a path.
"""
from pathlib import Path
import subprocess
import sys

import quotient_explorer as q
from symbolic_reachability import Graph


def reads(expr):
    return sum(1 << k for k in {k for t, k in expr if t == q.READ})


def search(model, graph, goal, initial):
    """Slice the acyclic forward CFG to the goal before exploring choices."""
    live = [0] * len(graph.nodes)
    representative = [-1] * len(graph.nodes)
    success = -2
    for i in sorted(graph.rank, key=graph.rank.get, reverse=True):
        pc = graph.nodes[i][0]
        if pc < 0:
            continue
        op = model.p[pc]
        if goal(i):
            representative[i] = success
            continue
        edges = graph.adj[i]
        labels = [representative[j] if graph.rank[j] > graph.rank[i] else -1 for j in edges]
        bits = 0
        for j, label in zip(edges, labels):
            if label != -1:
                bits |= live[j]
        if not labels or all(v == -1 for v in labels):
            continue
        label = labels[0]
        if op[0] == q.TEST:
            if labels[0] != labels[1]:
                bits |= reads(op[2])
                label = i
        elif bits & (1 << op[1]):
            bits &= ~(1 << op[1])
            if op[0] == q.SET:
                bits |= reads(op[2])
            label = i
        live[i], representative[i] = bits, label

    failed = set()
    route = []

    def visit(i, regs):
        if representative[i] == -1:
            return False
        pc = graph.nodes[i][0]
        op = model.p[pc]
        if goal(i):
            return True
        key = i, tuple((k, v) for k, v in sorted(regs.items()) if live[i] >> k & 1)
        if key in failed:
            return False
        failed.add(key)
        edges = graph.adj[i]
        if op[0] == q.TEST:
            j = edges[int(not q.ev(op[2], regs))]
            return graph.rank[j] > graph.rank[i] and visit(j, regs)
        j = edges[0]
        if graph.rank[j] <= graph.rank[i]:
            return False
        choice = op[0] in (q.MENU, q.DIALOG)
        if choice:
            values = range(op[2] if op[0] == q.MENU else 2)
        else:
            values = [q.ev(op[2], regs) if op[0] == q.SET else int(op[3])]
        for value in values:
            updated = regs.copy()
            q.write(updated, op[1], value)
            if choice:
                route.append(value)
            if visit(j, updated):
                return True
            if choice:
                route.pop()
        return False

    return route if visit(graph.entries[0], initial) else None


def decisions(model, graph, flag, initial):
    write = (q.SET, flag, ((q.LIT, 1),))
    return search(model, graph, lambda i: model.p[graph.nodes[i][0]] == write, initial)


def lean_slot(model, slot):
    label = model.slot_labels[slot]
    bank = "address" if label[0] == "d" else label[0]
    return f"⟨.{bank},{label[1:]}⟩"


def lean_store(model, items):
    return "[" + ",".join(f"({lean_slot(model, k)},{v})" for k, v in items) + "]"


class Execution:
    def __init__(self, model, rooms, initial):
        self.model = model
        self.rooms = rooms
        self.regs = initial.copy()
        self.required = {}
        self.writes = {}
        self.parts = []
        self.pc = model.scene_start[model.entries[0][0]]
        self.stack = []
        self.enabled = True
        self.last_disable = None
        assert self.eval(model.entries[0][1])

    def eval(self, expr):
        for tag, k in expr:
            if tag == q.READ and self.model.slot_banks[k] == 0 and k not in self.writes:
                self.required[k] = self.regs.get(k, 0)
        return q.ev(expr, self.regs)

    def write(self, k, value):
        self.regs.pop(k, None)
        if value:
            self.regs[k] = value
        if self.model.slot_banks[k] == 0:
            self.writes[k] = None

    def record(self, word):
        scene = self.model.op_scene[self.pc]
        if not self.parts or self.parts[-1][0] != scene:
            self.parts.append((scene, []))
        words = self.parts[-1][1]
        if word == "a1" and words and words[-1].startswith("a"):
            words[-1] = "a" + str(int(words[-1][1:]) + 1)
        else:
            words.append(word)

    def play(self, route, flag=None, stop=None):
        m = self.model
        choices = iter(route)
        attained = False
        for _ in range(100000):
            pc = self.pc
            if pc == stop:
                return
            op = m.p[pc]
            code = op[0]
            if attained and self.enabled and code in (q.NAR, q.MENU):
                self.record("i")
                break
            word = "a1"
            if code in (q.MENU, q.DIALOG):
                value = next(choices, 0)
                word = f"c{value}" if code == q.MENU else ("y" if value else "f")
                self.write(op[1], value)
            elif code == q.SET:
                self.write(op[1], self.eval(op[2]))
                attained |= op[1] == flag and self.regs.get(flag) == 1
            elif code == q.NAME:
                self.write(op[1], int(op[3]))
            elif code == q.SYS:
                self.enabled = op[1]
                if not self.enabled:
                    self.last_disable = pc
            elif code == q.NAR and self.rooms[pc]:
                word = f"n{self.rooms[pc]}"
            self.record(word)
            if code == q.TITLE or (code == q.RET and not self.stack):
                break
            if code == q.RET:
                self.pc = self.stack.pop()
            elif code == q.CALL:
                self.stack.append(pc + 1)
                self.pc = m.fwd[pc][0]
            elif code == q.TEST:
                self.pc = m.fwd[pc][int(not self.eval(op[2]))]
            elif code == q.NAR:
                self.pc += max(1, self.rooms[pc])
            else:
                self.pc = m.fwd[pc][0]
        else:
            raise ValueError("no first return")
        self.pc = None
        self.stack = []
        self.enabled = True
        self.regs = {k: v for k, v in self.regs.items() if m.slot_banks[k] == 0}
        for k, mode, guard in m.promotions:
            if self.eval(guard):
                self.write(k, mode)


def synthesize(model, rooms):
    graph = Graph(model, None)
    entry_guard = model.entries[1][1]
    mode, _, guard = next(rule for rule in model.promotions
                          if q.ev(entry_guard, {rule[0]: rule[1]}))
    flags = sorted({slot for tag, slot in guard if tag == q.READ and slot != mode})
    current = {}
    while not q.ev(entry_guard, current):
        for flag in flags:
            if current.get(flag) == 1:
                continue
            route = decisions(model, graph, flag, current)
            if route is not None:
                run = Execution(model, rooms, current)
                run.play(route, flag)
                assert run.regs.get(flag) == 1
                current = run.regs
                yield model.slot_labels[flag], run, route, flag
                break
        else:
            raise ValueError("no path to the remaining promotion writes")


def pack_batch_words(words):
    codes = []
    for word in words:
        tag = word[:1]
        rest = word[1:]
        if tag == "n":
            n = int(rest)
            if n >= 8192:
                raise ValueError(f"witness count too large: {word}")
            codes.append(n * 8 + 0)
        elif tag == "a":
            n = int(rest)
            if n >= 8192:
                raise ValueError(f"witness count too large: {word}")
            codes.append(n * 8 + 1)
        elif tag == "c":
            i = int(rest)
            if i >= 8192:
                raise ValueError(f"witness choice too large: {word}")
            codes.append(i * 8 + 2)
        elif tag == "y" and rest == "":
            codes.append(3)
        elif tag == "f" and rest == "":
            codes.append(4)
        elif tag == "i" and rest == "":
            codes.append(5)
        else:
            raise ValueError(f"invalid witness instruction {word}")
    packed = 0
    for code in reversed(codes):
        packed = packed * 65536 + code
    return len(codes), packed


def witness_parts(trace, enter, *, compact=False):
    parts = [".enter 0"] if enter else []
    for _, words in trace:
        if compact:
            count, packed = pack_batch_words(words)
            parts.append(f"s {count} {packed}")
        else:
            batch = " ".join(words)
            parts.append(f'.scene (batch! "{batch}")')
    return parts


def scene_views(trace):
    return "[" + ",".join(f"view{scene}" for scene, _ in trace) + "]"


def module_name(name):
    return name[:1].upper() + name[1:]


def write_shards(shard_dir, files):
    shard_dir.mkdir(parents=True, exist_ok=True)
    expected = set(files)
    for existing in shard_dir.iterdir():
        if existing.name not in expected:
            if existing.is_file():
                existing.unlink()
    for filename, content in files.items():
        (shard_dir / filename).write_text(content, encoding="utf-8", newline="\n")


def generate(path, target):
    m = q.load_model(path)
    rooms = [int(t[2]) if t[1] == "nar" else 0 for row in path.read_text().splitlines()
             if (t := row.split()) and t[0].isdigit()]
    header = "-- Generated by tools/segment_search.py from ExportModel.lean narration-room."
    data_lines = [header,
                  "import Clannad.BatchSyntax",
                  "namespace Clannad.Generated.UnlockData",
                  "set_option maxRecDepth 100000",
                  "private def s (k p : Nat) : WitnessPart := .scene (decodeBatchNat k p)"]
    shard_files = {}
    shard_imports = []
    segments = []
    fresh = {}
    marked = set()
    for name, run, route, flag in synthesize(m, rooms):
        for k, v in run.required.items():
            if k not in marked:
                fresh[k] = v
        marked.update(run.writes)
        # Recompute the reference using only the declared input cells.
        required = list(run.required.items())
        simulated = Execution(m, rooms, {k: v for k, v in reversed(required) if v})
        simulated.play(route, flag)
        assert simulated.parts == run.parts
        wparts = witness_parts(simulated.parts, enter=True, compact=True)
        views = scene_views(simulated.parts)
        regs = lean_store(m, reversed(simulated.regs.items()))
        writes = ",".join(lean_slot(m, k) for k in reversed(simulated.writes))
        data_lines.append(f"def {name} : List WitnessPart := [" + ",\n  ".join(wparts) + "]")
        mod = module_name(name)
        shard_imports.append(f"import Clannad.Generated.Unlock.{mod}")
        shard_lines = [header,
                       "import Clannad.Segment",
                       "import Clannad.ProgramIndex",
                       "import Clannad.Generated.UnlockData",
                       "namespace Clannad.Generated.Unlock",
                       "open Segment",
                       "set_option maxRecDepth 100000",
                       f"private def {name}Input : Store := {lean_store(m, required)}",
                       f"private def {name}Parts : List (Part program) := (attachViews {views} UnlockData.{name}).get rfl",
                       f"private def {name}Exit : Snapshot := ⟨{{regs := {regs}}},[{writes}]⟩",
                       f"private theorem {name}Proof : walk (Part.run {name}Input) ({name}Parts) (initial {name}Input) = some {name}Exit := by decide +kernel",
                       f"def {name} : Certified program := .ofParts {name}Input {name}Exit ({name}Parts) {name}Proof",
                       "end Clannad.Generated.Unlock"]
        shard_files[f"{mod}.lean"] = "\n".join(shard_lines) + "\n"
        segments.append(name)
        print(name, len(required), len(simulated.parts), flush=True)
    data_lines += ["def segments : List (List WitnessPart) := [" + ",".join(segments) + "]",
                   "end Clannad.Generated.UnlockData"]
    barrel_lines = [header] + shard_imports + [
        "namespace Clannad.Generated.Unlock",
        "open Segment",
        f"def inputs : Store := {lean_store(m, fresh.items())}",
        "def segments : List (Certified program) := [" + ",".join(segments) + "]",
        "end Clannad.Generated.Unlock"]
    target.with_name("UnlockData.lean").write_text("\n".join(data_lines) + "\n", encoding="utf-8", newline="\n")
    write_shards(target.with_suffix(""), shard_files)
    target.write_text("\n".join(barrel_lines) + "\n", encoding="utf-8", newline="\n")


def export_model(formal):
    subprocess.run(["lake", "build", "Clannad.Presentation", "Clannad.Replay"], cwd=formal, check=True)
    stream = formal / ".lake/segment-model.stream"
    with stream.open("wb") as output:
        subprocess.run(["lake", "env", "lean", "--run", "ExportModel.lean", "narration-room"],
                       cwd=formal, stdout=output, check=True)
    return stream


if __name__ == "__main__":
    sys.setrecursionlimit(30000)
    formal = Path(__file__).resolve().parents[1] / "formal"
    generate(export_model(formal), formal / "Clannad/Generated/Unlock.lean")
