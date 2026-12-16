"""Inventory and publication tests without network access or Lean builds."""

import tempfile
import unittest
from pathlib import Path

from completed import collect_extra, evidence, oid
from rebuild import SENSITIVE, make_item, publish_extra, reason_for, scan


class InventoryTests(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.source = Path(tmp.name)
        self.root = self.source / "trees"
        self.checkout = self.root / "c11"
        (self.checkout / ".git").mkdir(parents=True)
        self.base = b"theorem OMA.solution : True := by trivial\n"

    def test_inventory(self):
        paths = {}

        def add(path, content):
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)

        for name in ("a", "b", "c", "d", "e"):
            add(self.checkout / "proofs" / (name + ".lean"), self.base + name.encode())
        add(self.checkout / "reductions/oeis-a243374.R1.lean", self.base)
        add(self.checkout / ".oma/batch/queue.tsv",
            f"0\tproofs/a.lean\t{oid(self.base + b'a')}\ta\t0".encode())
        add(self.checkout / ".oma/batch/files" / oid(self.base + b"a"), self.base + b"a")
        add(self.source / "archive-stale-1214/c1/proofs/b.lean", self.base + b"b")
        add(self.source / "work/c2/a/check/statements/a.lean", self.base)
        add(self.source / "work/c1/a/submission.lean", self.base + b"f")
        for name in ("b", "c"):
            paths[name] = oid(self.base + name.encode()) if name == "b" else "0" * 40

        def git(_, command, *args):
            if command == "rev-parse":
                return "a" * 40
            if command == "ls-tree":
                return "".join(f"100644 blob {h}\tproofs/{n}.lean\n" for n, h in paths.items())
            if command == "status":
                return "".join(f"?? {p.relative_to(self.checkout)}\0" for p in self.checkout.rglob("*.lean"))
            self.fail(command)

        filed = {"sent": [{"oid": oid(self.base + b"d")}]}
        extra, _ = collect_extra(self.root, self.source, git, set(), filed, make_item, [], SENSITIVE)
        self.assertCountEqual([x["problem"] for x in extra], ["a", "a", "a", "c", "e"])
        self.assertEqual([x["problem"] for x in extra if x["upstream"]], ["c"])
        self.assertTrue(next(x for x in extra if x["path"].parent.name == "statements")["strict"])

    def test_reasons(self):
        (self.source / "results.tsv").write_text("2026-12-01\tc2\ta\tdesk-refused\tproof_pending\n")
        item = dict(path=Path("proofs/a.lean"), problem="a")
        self.assertEqual(reason_for(item, evidence(self.source), {}, {})[0], "beaten")
        self.assertEqual(reason_for(item, {}, {"status": "pending"}, {})[0], "beaten")
        self.assertEqual(reason_for(item, {}, {}, {})[0], "unfiled")

    def test_clean_and_publish(self):
        hit = b"pass" + b"word"
        self.assertIsNone(make_item(b"def " + hit + b" := 1", "a.lean", "", None)[0])
        item, reason = make_item(b"-- " + hit + b"\n" + self.base, "a.lean", "", Path("proofs/a.lean"))
        self.assertIsNone(reason)
        item.update(problem="a", blob=oid(self.base), result=dict(compiled=True, issues=[],
                    first="", lemmas=[("OMA.solution", 2, "OMA.solution : True", [])]))
        index = []
        publish_extra(self.source, index, [item], {}, {}, {}, {}, self.source, "abcd")
        self.assertEqual(index[0]["unfiled"], 1)
        self.assertEqual(index[0]["additional_files"][0]["checker"], "accepted")
        scan(self.source)


if __name__ == "__main__":
    unittest.main()
