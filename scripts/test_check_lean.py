"""Regression tests for transient failures, run with python3 -B scripts/test_check_lean.py."""

import json
import subprocess
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch

import check_lean as checker


class RetryTests(unittest.TestCase):
    def setUp(self):
        scratch = tempfile.TemporaryDirectory()
        self.addCleanup(scratch.cleanup)
        self.root = Path(scratch.name)
        self.item = dict(name="Foo.lean", path="Foo.lean", text="", code="", group="test",
                         imports=[], digest="", strict=False)
        self.cache = self.root / "checks/test/Foo.lean.json"

    def verify(self, results):
        stage = (self.root, {"LEAN_PATH": ""}, "lean")
        with patch.object(checker, "stage", return_value=stage), patch.object(checker.time, "sleep"), \
                patch.object(subprocess, "run", side_effect=results):
            checker.verify(None, None, self.root, [self.item], "revision", 20)

    def test_packages_and_staged_modules(self):
        for root in checker.ROOTS:
            self.assertTrue(checker.environment_error(f"unknown module prefix '{root}'"))
            self.assertTrue(checker.environment_error(
                f"object file '/x/{root}/Foo.olean' of module {root}.Foo does not exist"))
        self.assertFalse(checker.environment_error("unknown module prefix 'ArithmeticCertificates'"))
        self.assertFalse(checker.environment_error(
            "object file '/x/Base.olean' of module Base does not exist"))

    def test_abort_without_cache(self):
        for detail in ("failed to create thread", "unknown module prefix 'Plausible'",
                       "object file 'x.olean' of module OMAStatements.S_x does not exist"):
            results = iter([subprocess.CompletedProcess([], 1, "", detail)] * 4)
            with self.assertRaises(checker.EnvironmentFailure):
                self.verify(results)
            self.assertIsNone(next(results, None))
            self.assertFalse(self.cache.exists())
            self.assertNotIn("result", self.item)

    def test_failed_support_cannot_pass_through_a_stale_import(self):
        base = dict(self.item, name="Base.lean", support=True)
        target = dict(self.item, imports=["Base"])
        stage = (self.root, {"LEAN_PATH": ""}, "lean")
        failed = subprocess.CompletedProcess([], 1, "", "invalid declaration")
        success = subprocess.CompletedProcess([], 0, "", "")
        with patch.object(checker, "stage", return_value=stage), \
                patch.object(subprocess, "run", side_effect=[failed, success]):
            checker.verify(None, None, self.root, [target, base], "revision", 20)
        self.assertIn("imports an unchecked sibling", target["result"]["issues"])
        self.assertIn("Base.lean", target["result"]["first"])

    def test_recover_even_from_old_cache(self):
        self.cache.parent.mkdir(parents=True)
        self.cache.write_text(json.dumps({"first": "unknown module prefix 'Plausible'"}))
        self.verify([subprocess.CompletedProcess([], 1, "", "failed to create thread"),
                     subprocess.CompletedProcess([], 0, "", "")])
        self.assertEqual(json.loads(self.cache.read_text())["issues"], [])


if __name__ == "__main__":
    unittest.main()
