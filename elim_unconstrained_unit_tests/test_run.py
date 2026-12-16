import unittest

from run import model_values


class ModelValueTests(unittest.TestCase):
    def test_extracts_boolean_values_without_confusing_core_or_string(self):
        output = ('legacy\nsat\n(((= x "a(b)") true) ((= y 4) true))\n'
                  '(low high)\narena\nsat\n(((ite p q r) false))\n')
        checks = model_values(output)
        self.assertEqual(len(checks), 2)
        self.assertEqual([pair[1] for check in checks for pair in check],
                         ["true", "true", "false"])

    def test_rejects_truncated_or_unbalanced_values(self):
        for output in (")", "(((= x 4) true)"):
            with self.subTest(output=output), self.assertRaises(ValueError):
                model_values(output)


if __name__ == "__main__":
    unittest.main()
