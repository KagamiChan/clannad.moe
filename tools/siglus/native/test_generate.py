"""Check which x86 flag writes may be removed by the local compiler."""

import unittest

from generate import ALL_FLAGS, CF, ZF, SF, OF, required_flags


def flags(*program):
    # Each synthetic instruction occupies one unit. Branch operands use
    # those same units. These control-flow cases do not consult a guide.
    code = {}
    for pc, text in enumerate(program):
        op, _, raw = text.partition(" ")
        code[pc] = (1, op, raw)
    return required_flags(code)


class FlagTests(unittest.TestCase):
    def test_both_successors_must_overwrite_before_a_flag_is_dead(self):
        result = flags("cmp", "je 0x4", "sub", "ret", "add", "ret")
        self.assertEqual(result[0], ZF)
        self.assertEqual(result[2], ALL_FLAGS)
        self.assertEqual(result[4], ALL_FLAGS)
        self.assertEqual(flags("cmp", "je 0x3", "sub", "ret")[0], ALL_FLAGS)

    def test_preserved_carry_passes_through_increment(self):
        result = flags("cmp", "inc", "adc", "ret")
        self.assertEqual(result[0], CF)
        self.assertEqual(result[1], 0)
        self.assertEqual(result[2], ALL_FLAGS)

    def test_signed_condition_at_the_end_of_a_loop(self):
        result = flags("cmp", "mov", "loop 0x1", "cmovl", "sete", "add", "ret")
        self.assertEqual(result[0], ZF | SF | OF)

    def test_external_transfers_and_unknown_instructions_keep_all_flags(self):
        for op in ("call 0x20", "jmp eax", "jmp 0xff", "jb 0xff", "pushfd", "shl"):
            with self.subTest(op=op):
                self.assertEqual(flags("sub", op, "cmp", "ret")[0], ALL_FLAGS)

    def test_conditional_read_on_back_edge(self):
        # The only read of carry is above its write in address order.
        result = flags("setb", "add", "jne 0x0", "sub", "ret")
        self.assertEqual(result[1], CF | ZF)


if __name__ == "__main__":
    unittest.main()
