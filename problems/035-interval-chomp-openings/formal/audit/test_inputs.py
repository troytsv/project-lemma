"""Small positive and negative controls for the reader and diagnostic parsers. No Lean needed."""
import lzma
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import proof_inputs as source
from proof_build import check_reports
from proof_audit import check_diagnostics, altered


class Controls(unittest.TestCase):
    def test_single_stream(self):
        data = b"import Init\r\n"
        good = lzma.compress(data, format=lzma.FORMAT_XZ, check=lzma.CHECK_CRC64, preset=0)
        self.assertEqual(source.payload(good, len(data)), data)
        for blob, count in [(good + b"x", len(data)), (good + good, 2*len(data)),
                            (good[:-1], len(data)), (good, len(data)-1), (good, len(data)+1),
                            (lzma.compress(data, check=lzma.CHECK_CRC32), len(data))]:
            with self.assertRaises((ValueError, lzma.LZMAError)):
                source.payload(blob, count)

    def test_verified_bytes(self):
        pins, parts = source.inventory()
        n = "CrestPassLakeBottom"
        data = (source.HERE / f"{n}.lean").read_bytes()
        self.assertIn(b"\r\n", data)
        source.check_source(n, data, pins[n])
        with self.assertRaises(ValueError):
            source.check_source(n, data.replace(b"\r\n", b"\n"), pins[n])
        with self.assertRaises(ValueError):
            source.check_source(n, data, dict(pins[n], imports=[]))
        with self.assertRaises(ValueError):
            source.check_source(n, data, dict(pins[n], reports=pins[n]["reports"]+1))
        packet = parts["part-12.xz"]
        file = source.HERE / "bundles/part-12.xz"
        raw = source.payload(source.checked_bytes(file, packet["sha256"], packet["bytes"]),
                             packet["expanded"])
        first, second = packet["modules"][:2]
        prefix = raw[:pins[first]["bytes"]]
        source.check_source(first, prefix, pins[first])
        with self.assertRaises(ValueError):
            source.check_source(second, prefix, pins[second])
        with self.assertRaises(ValueError):
            source.checked_bytes(file, "0"*64, packet["bytes"])

    def test_multiplicity(self):
        with self.assertRaises(ValueError):
            source.distinct([("same",1),("same",1)])
        self.assertEqual(source.distinct([("first",1),("second",1)]), {"first":1, "second":1})
        change = altered({"type":"x = 1"}, "1", "2", "change")
        self.assertEqual(change["type"], "x = 2")
        for wrong in ("x = 0", "x = 1 + 1"):
            with self.assertRaises(ValueError):
                altered({"type":wrong}, "1", "2", "change")

    def test_axioms(self):
        check_reports("", 0, "Example")
        check_reports("'T' depends on axioms: [Classical.choice, propext]\n", 1, "Example")
        for wrong in ("'T' depends on axioms: [other]\n", "", "warning\n"):
            with self.assertRaises(ValueError):
                check_reports(wrong, 1, "Example")

    def test_failure_location(self):
        line = "Changes.lean:4:0: error: T does not have the independently specified proposition"
        check_diagnostics(line + "\n", [line])
        for bad in (line.replace(":4:", ":5:"), line.replace(" T ", " U "), "syntax error",
                    line + "\n" + line, ""):
            with self.assertRaises(ValueError):
                check_diagnostics(bad, [line])


if __name__ == "__main__":
    unittest.main()
