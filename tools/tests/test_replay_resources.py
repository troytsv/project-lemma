"""Resource evidence from old Linux attempts, with no compiler dependency."""
from pathlib import Path
import sys
import unittest

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "skills/project-lemma-publication/scripts"))
from replay_resources import measure


class ReplayResources(unittest.TestCase):
    def test_024_missing_module_log_is_not_an_inferred_peak_or_pass(self):
        data = measure("wall_seconds=171.75\npeak_rss_kib=4700508\n", "",
                       workers=2, limit_mib=8192, available_mib=12000)
        self.assertEqual(data["screen_mib"], 16384)
        self.assertTrue(data["over_budget"])
        self.assertEqual((data["diagnostic"], data["sample_modules"]), ("unknown", {}))

    def test_028_and_032_linux_failures_and_later_boundaries(self):
        for bad, limit, peak in (("ReflectionCore", 2850, 3305560), ("NutOrderOrientation", 2750, 3519964)):
            with self.subTest(module=bad):
                log = f"lean::memory_exception\nCalledProcessError: [... PosixPath('{bad}.lean')]"
                failed = measure(f"peak_rss_kib={peak}", log, workers=1, limit_mib=limit)
                self.assertEqual(failed["failed_module"], bad)
                self.assertEqual(failed["diagnostic"], "explicit Lean memory exception")
                self.assertGreater(failed["screen_mib"], limit)
        for count, peak, names in (
            (184, 4124624, {1: "ReflectionCore", 184: "AllCaps"}),
            (15, 4501824, {1: "NutOrderBoards", 2: "NutOrderPrimeCells",
                           8: "NutOrderOrientation", 15: "NutOrderAffineCase"}),
        ):
            slow = 184 if count == 184 else 2
            log = "\n".join(f"{i}/{count} {names.get(i, 'unit'+str(i))} {5 if i == slow else 2}.0s"
                            for i in range(1, count + 1))
            result = measure(f"peak_rss_kib={peak}", log + "\nPASS statement contracts",
                             limit_mib=6144, workers=1, watch=["NutOrderOrientation"])
            self.assertEqual(result["sample_modules"],
                             {"first": names[1], "last": names[count], "slowest_observed": names[slow]})
            self.assertEqual(result["module_seconds"]["NutOrderOrientation"], 2.0 if count == 15 else None)

    def test_002_interruptions_and_mixed_attempts(self):
        info = measure("", "1/605 First 1.1s\ninterrupted", workers=1, limit_mib=4096)
        self.assertEqual(info["diagnostic"], "unknown")
        self.assertNotIn("last", info["sample_modules"])
        self.assertIsNone(info["over_budget"])
        with self.assertRaisesRegex(ValueError, "Mixed"):
            measure("peak_rss_kib=5\npeak_rss_kib=4", "", workers=1, limit_mib=100)
        with self.assertRaisesRegex(ValueError, "module sequence"):
            measure("", "1/3 A 1s\n3/3 C 2s", workers=1, limit_mib=100)
