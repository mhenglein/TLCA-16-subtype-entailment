import unittest

from check_lean_sources import check


class SourceChecks(unittest.TestCase):
    def test_comments_and_strings(self):
        check("sample", '/- outer "--" /- sorry -/\n-- -/ def text := "sorry /-" -- admit')

    def test_rejects_code_after_comments(self):
        for code in ("theorem bad : False := by sorry", "private axiom bad : False",
                     "by admit", "by native_decide", "unsafe def f := 0",
                     "opaque f : Nat", "sorryAx", "@[implemented_by f]"):
            with self.subTest(code=code), self.assertRaises(ValueError):
                check("sample", "/- sorry /- nested -/ -/ " + code)
