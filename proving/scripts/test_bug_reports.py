"""Run with python3 -B proving/scripts/test_bug_reports.py."""

import runpy
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
bugs = runpy.run_path(str(Path(__file__).with_name("bug-reports.py")))
reports = runpy.run_path(str(ROOT / "scripts/check-reports.py"))
OWN = "https://github.com/them/it/"


def pull(number, state="open", merged=None, body="Fixes #7", own=OWN, when="2026-12-31T10:00:00Z", who="CONTRIBUTOR"):
    return {"event": "cross-referenced", "created_at": when,
            "source": {"issue": {"html_url": f"{own}pull/{number}", "state": state, "title": "A repair", "body": body, "author_association": who, "pull_request": {"merged_at": merged}}}}


def comment(who, when="2026-12-31T10:00:00Z"):
    return {"event": "commented", "author_association": who, "created_at": when, "body": "see [this](https://example.org)"}


def judge(state, *events, closed=None):
    issue = {"state": "closed" if closed else "open", "state_reason": closed, "closed_at": "2026-12-29T08:00:01Z" if closed else None}
    return bugs["judge"](state, "them/it", 7, issue, list(events), "2026-12-31T00:00:00Z")


class JudgeTests(unittest.TestCase):
    def test_a_repair_in_the_source_is_written_down(self):
        merged = pull(9, "closed", "2026-12-29T08:00:00Z")
        self.assertEqual(judge("open", merged, closed="completed"), (f"[repaired]({OWN}pull/9) on 29 Dec", []))
        self.assertEqual(judge(f"confirmed. A [repair]({OWN}pull/9) is proposed", merged, closed="completed")[0], f"[repaired]({OWN}pull/9) on 29 Dec")

    def test_a_repair_that_is_proposed_is_written_down_once(self):
        new, needs = judge("open", pull(9))
        self.assertEqual((new, needs), (f"open. A [repair]({OWN}pull/9) is proposed", []))
        self.assertEqual(judge(new, pull(9)), (None, []))
        self.assertEqual(judge(new, pull(9), pull(10))[1], [f"{OWN}pull/10 proposes a repair"])

    def test_a_proposal_that_was_closed_is_taken_back(self):
        state = f"confirmed. A [repair]({OWN}pull/9) is proposed"
        self.assertEqual(judge(state, pull(9, "closed")), ("confirmed", []))
        self.assertEqual(judge(state, pull(10), pull(9, "closed")), (f"confirmed. A [repair]({OWN}pull/10) is proposed", []))
        self.assertEqual(judge("confirmed", pull(9, "closed")), (None, [f"{OWN}pull/9 was closed without being taken"]))
        self.assertEqual(judge(state.replace("A [repair]", "Two: a [repair]"), pull(9, "closed"))[0], None)

    def test_which_repair_closed_a_report_has_to_be_clear(self):
        merged = pull(9, "closed", "2026-12-29T08:00:00Z")
        for events in ((merged, {"event": "reopened", "created_at": "2026-12-29T09:00:00Z"}), (merged, pull(10, "closed", "2026-12-29T07:00:00Z")), (pull(9, "closed", "2026-12-20T08:00:00Z"),)):
            new, needs = judge("open", *events, closed="completed")
            self.assertEqual((new, len(needs)), (None, 1), events)
        self.assertEqual(judge("open", pull(9), closed="not_planned")[0], None)

    def test_what_somebody_has_looked_at_does_not_come_back(self):
        old = "2026-12-30T10:00:00Z"
        self.assertEqual(judge("open", pull(9, body="like #7", when=old), comment("MEMBER", old)), (None, []))
        self.assertEqual(len(judge(f"[repaired]({OWN}pull/9) on 29 Dec", comment("MEMBER"), closed="completed")[1]), 1)

    def test_no_answer_is_no_good_news(self):
        for answer, found in (("It: timed out", None), ("It: 1.0 (2026-12-01)", []), ("It: 1.0 (2026-12-01), 1.1 (2026-12-29)", ["1.1"]),
                              ("It: 1.0 (2026-12-01), 1.1.0-look.at.example (2026-12-29), 1.1.0+that (2026-12-30)", ["1.1.0 (a preview)", "1.1.0"])):
            bugs["versions_since"].__globals__["versions"] = lambda library, answer=answer: answer
            self.assertEqual(bugs["versions_since"]("It", "2026-12-29"), found)
        pages = {1: [{"event": "labeled"}] * 100, 2: [comment("OWNER")]}
        bugs["timeline"].__globals__["github"] = lambda path: pages.get(int(path.rsplit("=", 1)[1]), {"error": "no"})
        self.assertEqual(len(bugs["timeline"]("them/it", 7)), 101)
        del pages[2]
        self.assertIsNone(bugs["timeline"]("them/it", 7))

    def test_what_is_in_doubt_is_for_a_person(self):
        for events, closed in (((), "completed"), ((), "not_planned"), ((pull(9, "closed", "2026-12-29T08:00:00Z"),), "not_planned"), ((pull(9, body="like #7"),), None), ((pull(9, body="Fixes #70"),), None),
                               ((comment("MEMBER"),), None), ((comment("OWNER"),), None)):
            new, needs = judge("open", *events, closed=closed)
            self.assertIsNone(new)
            self.assertEqual(len(needs), 1, (events, closed, needs))
        self.assertEqual(len(judge(f"open. A [repair]({OWN}pull/9) is proposed", pull(9, "closed", "2026-12-29T08:00:00Z"))[1]), 1)
        self.assertEqual(len(judge(f"[released]({OWN}) in 2.0")[1]), 1)

    def test_a_repair_by_a_stranger_is_for_a_person(self):
        self.assertEqual(judge("open", pull(9, who="NONE")), (None, [f"{OWN}pull/9 proposes a repair"]))
        self.assertEqual(judge("open", pull(9, who="FIRST_TIME_CONTRIBUTOR"))[0], None)
        # The number of one is the beginning of the number of another.
        state = f"open. A [repair]({OWN}pull/118) is proposed"
        self.assertEqual(judge(state, pull(118), pull(11, "closed", body="like #7", when="2026-12-30T10:00:00Z")), (None, []))

    def test_others_cannot_change_the_page_or_put_words_into_it(self):
        self.assertEqual(judge("open", pull(9, own="https://github.com/else/where/"), comment("NONE"), comment("MEMBER", "2026-12-30T10:00:00Z")), (None, []))
        self.assertNotIn("example.org", str(judge("open", comment("MEMBER"))))

    def test_the_sentences_follow_the_tables(self):
        page, readme = ((ROOT / name).read_text(encoding="utf-8") for name in (reports["BUGS"], reports["README"]))
        self.assertEqual((reports["with_numbers"](page, page), reports["with_numbers"](readme, page)), (page, readme))
        first = next(line for line in page.splitlines() if reports["states_of"](line))
        other = "open" if reports["states_of"](first)[0] in ("repaired", "released") else f"[repaired]({OWN}pull/9) on 29 Dec"
        changed = page.replace(first, first.rstrip("|").rsplit("|", 1)[0] + f"| {other} |")
        self.assertTrue(list(reports["check_bugs"](changed, readme)))
        self.assertEqual(list(reports["check_bugs"](reports["with_numbers"](changed, changed), reports["with_numbers"](readme, changed))), [])


if __name__ == "__main__":
    unittest.main()
