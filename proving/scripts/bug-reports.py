#!/usr/bin/env python3
# Copyright 2026 The Diesis contributors, https://github.com/michaelreaton/Diesis
# SPDX-License-Identifier: Apache-2.0
"""Prints what became of each report in proving/docs/bugs-found.md: what our page says, what its issue on GitHub says now, and the newest versions of the library on NuGet.

  python3 proving/scripts/bug-reports.py [DATE]      Only comments and events since DATE, such as 2026-12-31. Without it, all.
  python3 proving/scripts/bug-reports.py --write [--needs FILE]
                                                     Writes what GitHub answers without a doubt into the page, and the numbers into the page and the README: a repair that is
                                                     proposed, and a report that is closed with a repair in the source. The rest goes into FILE, for a person or an agent: what a
                                                     maintainer wrote, a report that is closed without a repair that we can see, and a new version that may have the repair.
                                                     Nobody but them writes "released", because that takes a trial, or "declined". The workflow reports.yml does this every day.

It reads with the login of the GitHub command line `gh`, and writes nothing there."""
import argparse
import gzip
import json
import re
import runpy
import subprocess
import urllib.request
from concurrent.futures import ThreadPoolExecutor
from datetime import datetime
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
PAGE, README = ROOT / "proving/docs/bugs-found.md", ROOT / "README.md"
MAINTAINERS = ("OWNER", "MEMBER", "COLLABORATOR")
PACKAGES = {"Math.NET Numerics": "MathNet.Numerics", "BigDecimal": "ExtendedNumerics.BigDecimal"}  # the others have the name of the library


def github(path):
    answer = subprocess.run(["gh", "api", path], capture_output=True, text=True)
    return json.loads(answer.stdout) if answer.returncode == 0 else {"error": answer.stderr.strip()[:200]}


def rows():
    for line in PAGE.read_text(encoding="utf-8").splitlines():
        cells = [cell.strip() for cell in line.strip().strip("|").split(" | ")]
        if line.startswith("| ") and len(cells) == 4 and (issue := re.search(r"\]\(https://github\.com/([^/]+/[^/]+)/issues/(\d+)\)", cells[1])):
            yield cells[0], issue.group(1), int(issue.group(2)), re.sub(r"\]\([^)]*\)|\[", "", cells[3])


def look(row, since):
    library, repository, number, ours = row
    issue = github(f"repos/{repository}/issues/{number}")
    out = [f"{library}: https://github.com/{repository}/issues/{number}", f"  we say: {ours}"]
    if "error" in issue:
        return "\n".join([*out, f"  no answer: {issue['error']}"])
    labels = ", ".join(label["name"] for label in issue["labels"])
    out.append(f"  GitHub: {issue['state']}{' as ' + issue['state_reason'] if issue.get('state_reason') else ''}, {issue['comments']} comments{', marked ' + labels if labels else ''}")
    events = github(f"repos/{repository}/issues/{number}/timeline?per_page=100")
    for event in events if isinstance(events, list) else []:
        when, who = event.get("created_at") or "", (event.get("actor") or event.get("user") or {}).get("login", "?")
        if when < since:
            continue
        if event["event"] == "commented":
            out.append(f"    {when[:10]} {who} ({event.get('author_association', '')}): {' '.join((event.get('body') or '').split())[:300]}")
        elif event["event"] == "cross-referenced":
            source = event.get("source", {}).get("issue", {})
            merged = (source.get("pull_request") or {}).get("merged_at")
            out.append(f"    {when[:10]} {source.get('html_url')}: {'merged ' + merged[:10] if merged else source.get('state')}")
        elif event["event"] in ("closed", "reopened", "labeled", "assigned", "milestoned"):
            out.append(f"    {when[:10]} {event['event']} by {who}")
    return "\n".join(out)


def versions(library):
    package = PACKAGES.get(library, library)

    def get(url):
        with urllib.request.urlopen(url, timeout=60) as response:
            data = response.read()
        return json.loads(gzip.decompress(data) if data[:2] == b"\x1f\x8b" else data)

    try:
        pages = get(f"https://api.nuget.org/v3/registration5-gz-semver2/{package.lower()}/index.json")["items"][-2:]
        entries = [item["catalogEntry"] for page in pages for item in (page.get("items") or get(page["@id"])["items"])]
        return f"{package}: " + ", ".join(f"{e['version']} ({e['published'][:10]})" for e in sorted(entries, key=lambda e: e["published"])[-3:])
    except (OSError, KeyError, ValueError) as fault:
        return f"{package}: {fault}"


def day(date):
    d = datetime.strptime(date[:10], "%Y-%m-%d")
    return f"{d.day} {d:%b}"


def judge(state, repository, number, issue, events, since):
    """The new text of a report's last column, or None, and what somebody has to look at. Every link is made here, and nothing that somebody wrote there is repeated."""
    needs, own, word = [], f"https://github.com/{repository}/", re.match(r"\[?(\w+)", state).group(1)
    repairs = {}
    for event in events:
        source = (event.get("source") or {}).get("issue") or {}
        pull = re.fullmatch(re.escape(own) + r"pull/(\d+)", source.get("html_url") or "", re.I)
        if event.get("event") == "cross-referenced" and pull and source.get("pull_request"):
            text = f"{source.get('title') or ''}\n{source.get('body') or ''}"
            closes = re.search(rf"\b(close[sd]?|fix(e[sd])?|resolve[sd]?)\b:?\s+(#|{re.escape(own)}issues/|{re.escape(repository)}#){number}\b", text, re.I)
            repairs[f"{own}pull/{pull.group(1)}"] = (source["pull_request"].get("merged_at"), source.get("state"), bool(closes))
    merged = sorted((when, url) for url, (when, _, closes) in repairs.items() if when and closes)
    said = [f"somebody of the project wrote on {day(e['created_at'])}" for e in events
            if e.get("event") == "commented" and e.get("author_association") in MAINTAINERS and (e.get("created_at") or "") >= since]
    if word in ("open", "confirmed"):
        if issue["state"] == "closed":
            if merged and issue.get("state_reason") == "completed":
                return f"[repaired]({merged[-1][1]}) on {day(merged[-1][0])}", needs
            needs.append("it is closed, and no repair names it")
        for url, (when, now, closes) in repairs.items():
            if url in state:
                if now == "closed":
                    needs.append(f"the repair {url} is {'in the source, and the report is still open' if when else 'closed without being taken'}")
            elif now == "open" and closes:
                return (state + f". A [repair]({url}) is proposed" if "proposed" not in state else None), [*needs, *([f"one more repair is proposed: {url}"] if "proposed" in state else []), *said]
            elif issue["state"] == "open":
                needs.append(f"{url} speaks about it")
        needs += said
    elif word in ("repaired", "released") and issue["state"] == "open":
        needs.append(f"we say {word}, and it is open")
    elif word == "declined" and merged:
        needs.append("we say declined, and there is a repair")
    return None, needs


def versions_since(library, date):
    answer = versions(library)
    return [version for version, published in re.findall(r"(\d[\w.+-]*) \((\d{4}-\d\d-\d\d)\)", answer) if published >= date]


def update(since):
    """Changes the page and the README, and gives back what somebody has to look at."""
    found, needs = [row for row in rows()], []
    page = PAGE.read_text(encoding="utf-8")
    with ThreadPoolExecutor(8) as pool:
        answers = list(pool.map(lambda r: (github(f"repos/{r[1]}/issues/{r[2]}"), github(f"repos/{r[1]}/issues/{r[2]}/timeline?per_page=100")), found))
    for (library, repository, number, _), (issue, events) in zip(found, answers):
        link = f"https://github.com/{repository}/issues/{number}"
        if "error" in issue or not isinstance(events, list):
            needs.append(f"{library}, {link}: GitHub gives no answer about it")
            continue
        line, = (line for line in page.splitlines() if line.startswith(f"| {library} |") and f"({link})" in line)
        state = line.rstrip().removesuffix("|").rstrip().rsplit(" | ", 1)[1]
        new, look_at = judge(state, repository, number, issue, events, since)
        if new:
            page = page.replace(line, line.replace(f" | {state} |", f" | {new} |"))
        if (new or state).startswith("[repaired]") and (out := versions_since(library, (issue.get("closed_at") or since)[:10])):
            look_at.append(f"version {out[-1]} came out after the repair. Try it with the example of the report")
        needs += [f"{library}, {link}: {what}" for what in look_at]
    reports = runpy.run_path(str(ROOT / "scripts/check-reports.py"))
    PAGE.write_text(reports["with_numbers"](page, page), encoding="utf-8", newline="\n")
    README.write_text(reports["with_numbers"](README.read_text(encoding="utf-8"), page), encoding="utf-8", newline="\n")
    return needs


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("since", nargs="?", default="")
    parser.add_argument("--write", action="store_true")
    parser.add_argument("--needs", type=Path)
    given = parser.parse_args()
    if given.write:
        looked = re.search(r"^Last looked at for version \S+, on (\d+ \w+ \d{4})\.$", PAGE.read_text(encoding="utf-8"), re.M).group(1)
        needs = update(given.since or f"{datetime.strptime(looked, '%d %B %Y'):%Y-%m-%d}")
        print("\n".join(needs) if needs else "Nobody has to look at a report.")
        if given.needs:
            given.needs.write_text("".join(f"- {need}\n" for need in needs), encoding="utf-8")
        return
    found = list(rows())
    with ThreadPoolExecutor(8) as pool:
        print("\n".join(pool.map(lambda row: look(row, given.since), found)))
        print("\nNewest versions on NuGet")
        print("\n".join(pool.map(versions, dict.fromkeys(row[0] for row in found))))


if __name__ == "__main__":
    main()
