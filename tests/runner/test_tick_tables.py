#!/usr/bin/env python3
"""The `equal` cell of tick_tables.py is ticked only from a complete, passing
proof result of the checked-out commit. Fixtures are synthetic; they prove no claim."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import importlib.util

spec = importlib.util.spec_from_file_location("tick_tables", Path(__file__).with_name("tick_tables.py"))
tick = importlib.util.module_from_spec(spec)
spec.loader.exec_module(tick)

COMMIT = "0" * 40


def record(targets):
    return {"registered": True, "proved": True, "checks": {
        "registration": True, "statement": True, "axioms": True, "kernel_replay": True,
        "callees": True, "built_code": {t: True for t in targets}}}


def result(isa, targets):
    return {"isa": isa, "commit": COMMIT, "functions": {
        "ssz_hash_pair": record(targets),
        "ssz_serialize": {"registered": False, "proved": False}}}


X86 = ["linux-x86_64", "windows-x86_64", "macos-x86_64"]
RV = ["linux-riscv64"]


class ProofCellTests(unittest.TestCase):
    def setUp(self):
        self.proofs = {"x86_64": result("x86_64", X86), "riscv64": result("riscv64", RV)}

    def test_complete_result_ticks(self):
        self.assertTrue(tick.proved("ssz_hash_pair", "x86_64", self.proofs))
        self.assertTrue(tick.proved("ssz_hash_pair", "riscv64", self.proofs))

    def test_missing_isa_or_function_stays_empty(self):
        self.assertFalse(tick.proved("ssz_hash_pair", "arm64", self.proofs))
        self.assertFalse(tick.proved("ssz_level_root", "x86_64", self.proofs))
        self.assertFalse(tick.proved("ssz_serialize", "x86_64", self.proofs))

    def test_each_failed_check_clears_the_cell(self):
        for name in tick.PROOF_CHECKS:
            for bad in (False, None, "skipped"):
                proofs = copy.deepcopy(self.proofs)
                proofs["x86_64"]["functions"]["ssz_hash_pair"]["checks"][name] = bad
                self.assertFalse(tick.proved("ssz_hash_pair", "x86_64", proofs), (name, bad))
            proofs = copy.deepcopy(self.proofs)
            del proofs["x86_64"]["functions"]["ssz_hash_pair"]["checks"][name]
            self.assertFalse(tick.proved("ssz_hash_pair", "x86_64", proofs), name)

    def test_every_supported_os_needs_built_code(self):
        for target in X86:
            proofs = copy.deepcopy(self.proofs)
            proofs["x86_64"]["functions"]["ssz_hash_pair"]["checks"]["built_code"][target] = False
            self.assertFalse(tick.proved("ssz_hash_pair", "x86_64", proofs), target)
            del proofs["x86_64"]["functions"]["ssz_hash_pair"]["checks"]["built_code"][target]
            self.assertFalse(tick.proved("ssz_hash_pair", "x86_64", proofs), target)

    def test_the_proved_field_alone_does_not_tick(self):
        proofs = copy.deepcopy(self.proofs)
        proofs["x86_64"]["functions"]["ssz_hash_pair"]["checks"]["statement"] = False
        self.assertTrue(proofs["x86_64"]["functions"]["ssz_hash_pair"]["proved"])
        self.assertFalse(tick.proved("ssz_hash_pair", "x86_64", proofs))

    def test_results_of_another_commit_are_ignored(self):
        with tempfile.TemporaryDirectory() as folder:
            sub = Path(folder) / "proof-checks-x86_64"
            sub.mkdir()
            (sub / "proofs-x86_64.json").write_text(json.dumps(result("x86_64", X86)))
            self.assertIn("x86_64", tick.load_proofs(folder, COMMIT))
            self.assertEqual(tick.load_proofs(folder, "1" * 40), {})

    def test_results_need_the_reviewed_revision_and_current_attempt_in_ci(self):
        context = {"expected_commit": "1" * 40, "ci_run": "123", "ci_attempt": "2"}
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "proofs-x86_64.json"
            report = result("x86_64", X86)
            path.write_text(json.dumps(report))
            self.assertEqual(tick.load_proofs(folder, COMMIT, context=context), {})
            report.update(context)
            path.write_text(json.dumps(report))
            self.assertIn("x86_64", tick.load_proofs(folder, COMMIT, context=context))
            self.assertEqual(tick.load_proofs(folder, COMMIT, context={**context, "ci_attempt": "1"}), {})
            self.assertEqual(tick.load_proofs(folder, COMMIT, context={**context, "expected_commit": "2" * 40}), {})

    def test_table_cells(self):
        graphs = {isa: {} for isa, _ in tick.ISAS}
        with tempfile.TemporaryDirectory() as results:
            text = tick.table("ssz_hash_pair", "L0", results, graphs, {}, self.proofs)
        rows = {line.split("|")[1].strip(): line.split("|")[5].strip()
                for line in text.splitlines() if line.startswith("| ") and "ISA" not in line}
        self.assertEqual(rows, {"x86-64": tick.TICK, "ARM64": "", "RISC-V": tick.TICK})


if __name__ == "__main__":
    unittest.main()
