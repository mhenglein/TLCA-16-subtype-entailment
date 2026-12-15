"""Regression tests for coverage checks that Imprimatur does not perform."""
import json
import unittest

from check import HERE, ROOT, check_sources, references


class CoverageTests(unittest.TestCase):
    def setUp(self):
        self.rows = json.loads((ROOT / "paper/lean-map.json").read_text())["entries"]
        self.lines = (HERE / "statements.tex").read_text().splitlines()

    def test_missing_result(self):
        with self.assertRaisesRegex(ValueError, "every result"):
            references(self.rows, self.lines[2:])

    def test_unpinned_check(self):
        self.lines[1] = r"\leancheck" + self.lines[1].split("]", 1)[1]
        with self.assertRaisesRegex(ValueError, "pinned leancheck"):
            references(self.rows, self.lines)

    def test_wrong_result_label(self):
        self.lines[0], self.lines[2] = self.lines[2], self.lines[0]
        with self.assertRaisesRegex(ValueError, "pinned leancheck"):
            references(self.rows, self.lines)

    def test_missing_declaration(self):
        self.rows[0]["declarations"].append(["Other", "some_result"])
        with self.assertRaisesRegex(ValueError, "wrong number"):
            references(self.rows, self.lines)

    def test_same_name_in_another_file(self):
        key = "Subtail.EntailmentDecision.entailsCheck_correct"
        expected = {key: {"path": "Subtail/EntailmentDecision.lean", "line": 1}}
        other = {"path": "Subtail/FiniteTreeDecision.lean", "line": 1}
        with self.assertRaisesRegex(ValueError, "extracted"):
            check_sources(expected, {key: {"decl": key, "source": other}})


if __name__ == "__main__":
    unittest.main()
