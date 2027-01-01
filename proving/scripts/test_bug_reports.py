"""Run with python3 -B proving/scripts/test_bug_reports.py."""

import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
bugs = runpy.run_path(str(Path(__file__).with_name("bug-reports.py")))
reports = runpy.run_path(str(ROOT / "scripts/check-reports.py"))
OWN = "https://github.com/them/it/"


def pull(number, state="open", merged=None, body="Fixes #7", own=OWN):
    return {"event": "cross-referenced", "created_at": "2026-12-28T10:00:00Z",
            "source": {"issue": {"html_url": f"{own}pull/{number}", "state": state, "title": "A repair", "body": body, "pull_request": {"merged_at": merged}}}}


def comment(who, when="2026-12-31T10:00:00Z"):
    return {"event": "commented", "author_association": who, "created_at": when, "body": "see [this](https://example.org)"}


def judge(state, *events, closed=None):
    issue = {"state": "closed" if closed else "open", "state_reason": closed}
    return bugs["judge"](state, "them/it", 7, issue, list(events), "2026-12-31")


class JudgeTests(unittest.TestCase):
    def test_a_repair_in_the_source_is_written_down(self):
        merged = pull(9, "closed", "2026-12-29T08:00:00Z")
        self.assertEqual(judge("open", merged, closed="completed"), (f"[repaired]({OWN}pull/9) on 29 Dec", []))
        self.assertEqual(judge(f"confirmed. A [repair]({OWN}pull/9) is proposed", merged, closed="completed")[0], f"[repaired]({OWN}pull/9) on 29 Dec")

    def test_a_repair_that_is_proposed_is_written_down_once(self):
        new, needs = judge("open", pull(9))
        self.assertEqual((new, needs), (f"open. A [repair]({OWN}pull/9) is proposed", []))
        self.assertEqual(judge(new, pull(9)), (None, []))
        self.assertEqual(judge(new, pull(9), pull(10))[1], [f"one more repair is proposed: {OWN}pull/10"])

    def test_what_is_in_doubt_is_for_a_person(self):
        for events, closed in (((), "completed"), ((), "not_planned"), ((pull(9, "closed", "2026-12-29T08:00:00Z"),), "not_planned"), ((pull(9, body="like #7"),), None), ((pull(9, body="Fixes #70"),), None),
                               ((comment("MEMBER"),), None), ((comment("OWNER"),), None)):
            new, needs = judge("open", *events, closed=closed)
            self.assertIsNone(new)
            self.assertEqual(len(needs), 1, (events, closed, needs))
        self.assertEqual(len(judge(f"open. A [repair]({OWN}pull/9) is proposed", pull(9, "closed"))[1]), 1)
        self.assertEqual(len(judge(f"[released]({OWN}) in 2.0")[1]), 1)

    def test_others_cannot_change_the_page_or_put_words_into_it(self):
        self.assertEqual(judge("open", pull(9, own="https://github.com/else/where/"), comment("NONE"), comment("MEMBER", "2026-12-30T10:00:00Z")), (None, []))
        self.assertNotIn("example.org", str(judge("open", comment("MEMBER"))))

    def test_the_sentences_follow_the_tables(self):
        page, readme = ((ROOT / name).read_text(encoding="utf-8") for name in (reports["BUGS"], reports["README"]))
        self.assertEqual((reports["with_numbers"](page, page), reports["with_numbers"](readme, page)), (page, readme))
        changed = page.replace("| open |", f"| [repaired]({OWN}pull/9) on 29 Dec |", 1)
        self.assertTrue(list(reports["check_bugs"](changed, readme)))
        self.assertEqual(list(reports["check_bugs"](reports["with_numbers"](changed, changed), reports["with_numbers"](readme, changed))), [])


if __name__ == "__main__":
    unittest.main()
