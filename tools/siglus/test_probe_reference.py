"""Reference digest file (.sigref) format tests for probe.py."""

from io import BytesIO
from pathlib import Path
import struct
from tempfile import TemporaryDirectory
import unittest

from probe import SessionError, check_events, record_events, reference_header, write_reference


class ReferenceTests(unittest.TestCase):
    def setUp(self):
        self.rows = ["frame=0 A=1", "option 1 enabled=1 Unique label", "frame=1 A=2"]
        self.digests = bytearray()
        self.assertEqual(list(record_events(self.rows, self.digests)), self.rows)

    def test_round_trip_does_not_record_text_or_overwrite(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "session.sigref"
            write_reference(file, 123, False, self.digests)
            with self.assertRaises(FileExistsError):
                write_reference(file, 456, True, self.digests)
            data = file.read_bytes()
        self.assertNotIn(b"Unique label", data)
        source = BytesIO(data)
        self.assertEqual(reference_header(source, None, False), (123, 3, ()))
        self.assertEqual(list(check_events(self.rows, source, 3)), self.rows)
        for epoch, prompt in ((124, False), (None, True)):
            with self.assertRaises(SessionError):
                reference_header(BytesIO(data), epoch, prompt)

    def test_watch_list_round_trips_and_v1_references_remain_readable(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "watched.sigref"
            write_reference(file, 123, False, self.digests, dispatch=True, watch=("F:613", "G:35"))
            data = file.read_bytes()
        source = BytesIO(data)
        self.assertEqual(reference_header(source, None, False, True), (123, 3, ("F:613", "G:35")))
        self.assertEqual(list(check_events(self.rows, source, 3)), self.rows)
        # Legacy SL6751v1 files without embedded watch metadata still validate.
        v1 = struct.pack("<8sIBI", b"SL6751v1", 123, 2, 3) + bytes(self.digests)
        v1_source = BytesIO(v1)
        self.assertEqual(reference_header(v1_source, None, False, True), (123, 3, None))
        self.assertEqual(list(check_events(self.rows, v1_source, 3)), self.rows)
        # Corrupt or invalid watch entries are rejected.
        bad = struct.pack("<8sIBIH", b"SL6751v2", 123, 0, 3, 5) + b"BAD:!" + bytes(self.digests)
        with self.assertRaisesRegex(SessionError, "watch list"):
            reference_header(BytesIO(bad), None, False)

    def test_dispatch_witness_requires_the_same_fetch_coverage(self):
        with TemporaryDirectory() as root:
            file = Path(root) / "session.sigref"
            write_reference(file, 123, False, self.digests, dispatch=True)
            data = file.read_bytes()
        self.assertEqual(reference_header(BytesIO(data), None, False, True), (123, len(self.rows), ()))
        with self.assertRaisesRegex(SessionError, "dispatch"):
            reference_header(BytesIO(data), None, False)

    def test_wrong_branch_and_changed_menu_are_rejected(self):
        for index in (0, 1, 2):
            changed = self.rows.copy()
            changed[index] += "!"
            with self.subTest(index=index), self.assertRaisesRegex(SessionError, f"record #{index+1}"):
                list(check_events(changed, BytesIO(self.digests), 3))

    def test_truncated_and_extra_records_fail(self):
        for data, count in ((self.digests[:-1], 3), (self.digests+b"!", 3),
                            (self.digests, 4), (self.digests, 2)):
            with self.subTest(length=len(data), count=count), self.assertRaises(SessionError):
                list(check_events(self.rows, BytesIO(data), count))
        for data in (b"", bytes(32)):
            with self.assertRaises(SessionError):
                reference_header(BytesIO(data), None, False)


if __name__ == "__main__":
    unittest.main()
