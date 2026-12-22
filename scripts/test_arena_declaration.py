"""Run with python3 -B scripts/test_arena_declaration.py in the Arena environment."""

from pathlib import Path
import runpy
import unittest
from unittest.mock import patch

tool = runpy.run_path(str(Path(__file__).with_name("arena-declaration.py")))
OLD = "a" * 40
NEW = "b" * 40
TEXT = f"""description: |
  See {tool['URL']}/blob/{OLD}/docs/design.md
url: {tool['URL']}
rev: "{OLD}"
language: csharp
build: |
  echo build
run: |
  echo version: 11
"""


class DeclarationTests(unittest.TestCase):
    def test_add_and_update_a_single_quoted_version_without_changing_commands(self):
        with self.assertRaisesRegex(ValueError, "version"):
            tool["check"](TEXT, OLD, "1.1.0")
        created = tool["prepare"](TEXT, NEW, "1.1.0")
        row = tool["check"](created, NEW, "1.1.0")
        self.assertIn(NEW, row["description"])
        self.assertEqual(row["run"], "echo version: 11\n")
        updated = tool["prepare"](created, OLD, "1.2.0-rc.1")
        self.assertEqual(tool["check"](updated, OLD, "1.2.0-rc.1")["version"], "1.2.0-rc.1")
        self.assertEqual(tool["prepare"](updated, OLD, "1.2.0-rc.1"), updated)

    def test_profile_upgrade_is_idempotent_and_does_not_change_the_run_command(self):
        old = TEXT.replace("echo build", "for profile in 4.36.0 4.38.0-rc1; do\n    echo $profile\n  done")
        migrate = tool["update_profiles"]
        new = migrate(old)
        self.assertEqual(migrate(new), new)
        data = tool["check"](tool["prepare"](new, NEW, "1.2.0"), NEW, "1.2.0")
        self.assertEqual(data["run"], tool["declaration"](old)["run"])
        self.assertIn("4.36.0 4.37.0 4.37.1 4.38.0-rc1", data["build"])
        for text in [TEXT, old.replace("4.36.0", "4.35.0"),
                     old.replace("echo version: 11", "for profile in 4.36.0 4.38.0-rc1; do")]:
            with self.assertRaises(ValueError):
                migrate(text)

    def test_fail_closed_on_stale_or_ambiguous_metadata(self):
        check = tool["check"]
        for text in [TEXT + "version: 1.1\n", TEXT + "version: '1.0.0'\n",
                     TEXT + "version: '1.1.0'\nversion: '1.1.0'\n",
                     TEXT.replace("Diesis", "Other") + "version: '1.1.0'\n"]:
            with self.assertRaises(ValueError):
                check(text, OLD, "1.1.0")
        with self.assertRaisesRegex(ValueError, "revision"):
            check(TEXT + "version: '1.1.0'\n", NEW, "1.1.0")
        xml = b"<Project><PropertyGroup><Version>1.1.0</Version></PropertyGroup></Project>"
        with patch("subprocess.check_output", side_effect=[NEW, xml, NEW, xml]):
            self.assertEqual(tool["release"]("HEAD", "1.1.0"), NEW)
            with self.assertRaisesRegex(ValueError, "declares"):
                tool["release"]("HEAD", "1.0.0")


if __name__ == "__main__":
    unittest.main()
