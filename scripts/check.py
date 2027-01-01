#!/usr/bin/env python3
"""Organum's checks that Lean does not already do: rules 3 to 5 of README.md.
`lake check` (run first by CI) builds in a sandbox, replays every
declaration through the kernel and rejects axioms beyond the standard three.
No dependencies beyond Python 3.11 or later.

  check.py text          the text rules alone; run by CI before anything is built
  check.py check         all rules; run by CI after `lake check`
  check.py name FILE     rename the records in FILE to their hash names (build first)
  check.py certificates  print every claim's certificate as JSON

Environment for `check` (set by CI on pull requests; leave unset elsewhere):
  BASE_SHA        compare against this commit (append-only, intake rules)
  PR_AUTHOR       GitHub login of the pull request's author
  LAKE_URL        public base URL of the lake; objects are at LAKE_URL/<hash>
"""

import datetime
import functools
import json
import os
import re
import subprocess
import sys
import urllib.parse
import urllib.request
from pathlib import Path

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fingerprint

BOT = "organum-bot[bot]"
CORE = "Organum/Core.lean"
MAX_BYTES = 100_000
FORBIDDEN = [
    "axiom",
    "sorry",
    "native_decide",
    "run_cmd",
    "run_tac",
    "run_elab",
    "run_meta",
    "by_elab",
    "elab",
    "macro",
    "syntax",
    "notation",
    "initialize",
    "unsafe",
    "extern",
    "implemented_by",
    "set_option",
    "attribute",
    "macro_rules",
    "elab_rules",
    "builtin_initialize",
    "declare_syntax_cat",
    "infix",
    "infixl",
    "infixr",
    "prefix",
    "postfix",
    "notation3",
    "simproc",
    "include_str",
    "include_bytes",
    "load_dynlib",
    "dbg_trace",
]
RECORD = r"R[0-9a-f]{32}"
# The ways in that Organum/Standard.lean lists.
WAYS = r"manual|(fetch|formaliser|run|program|instrument|person|paper):\s?\S.*"
# The rules themselves. They aren't entries: maintainers change them, and all else is checked alike.
RULES = r"Organum/(Core|Standard|Principles|Platform\w*)\.lean"

errors = []


def err(msg):
    errors.append(msg)


def report_errors():
    for x in errors:
        print("::error::" + x)


def record_name(e):
    """R + first 32 hex of the record's fingerprint (fingerprint.py), which leaves its own name out,
    so the name does not depend on itself."""
    return "R" + exported().record(e["name"], e["doc"])[:32]


@functools.cache
def exported():
    """What the built files declare, as data."""
    out = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/Export.lean", *modules()],
        capture_output=True,
        text=True,
        encoding="utf-8",
    )
    if out.returncode:
        sys.exit("::error::Export.lean failed: " + one_line(out.stderr + out.stdout))
    return fingerprint.Data([out.stdout])


def one_line(text):
    return text.strip().replace("\n", " ")


def short(e):
    return e["name"].rsplit(".", 1)[-1]


def path_of(e):
    return "Organum/" + e["module"][len("Organum.") :] + ".lean"


def code_only(text):
    """(code, problem): the text with comments and strings blanked out. Forms this
    simple reading does not cover (raw and interpolated strings, « » names, a quote as a
    character literal) are a problem, never a guess."""
    out, i, n = [], 0, len(text)
    while i < n:
        two = text[i : i + 2]
        if two == "/-":
            if text[i : i + 4] in ("/--/", "/-!/"):
                return "", "unclear comment `/--/`"
            i = after_comment(text, i)
            out.append(" ")
        elif two == "--":
            while i < n and text[i] != "\n":
                i += 1
        elif text[i] == '"':
            if problem := unclear_string("".join(out[-200:])):
                return "", problem
            i += 1
            while i < n and text[i] != '"':
                i += 2 if text[i] == "\\" else 1
            i += 1
            out.append('""')
        elif text[i] in "«»":
            return "", "name in « »"
        else:
            out.append(text[i])
            i += 1
    return "".join(out), None


def after_comment(text, i):
    """Where the comment that begins at i ends. Comments can stand inside comments."""
    depth, i = 1, i + 2
    while i < len(text) and depth:
        step = {"/-": 1, "-/": -1}.get(text[i : i + 2], 0)
        depth, i = depth + step, i + (2 if step else 1)
    return i


def unclear_string(before):
    """Why the quote that follows this code doesn't begin an ordinary string, or None."""
    word = re.search(r"[\w'.]*$", before.rstrip("#"))[0]
    if before.endswith(("'", "'\\")):
        return "quote in a character literal (use a string or Char.ofNat 34)"
    if before.rstrip().endswith("!"):
        return "interpolated string"
    if word.endswith("r") and not re.fullmatch(r"[A-Za-z_]{2,}", word):
        return "raw string"
    return None


def entry_files():
    return sorted(f for f in os.listdir("Organum") if f.endswith(".lean"))


def modules():
    return ["Organum." + f.removesuffix(".lean") for f in entry_files()]


def shape(path):
    """Rule 4, from the text: size, imports, nothing that runs at build time."""
    stem = path.removeprefix("Organum/").removesuffix(".lean")
    text = Path(path).read_text(encoding="utf-8")
    if "/" in stem:
        err(f"{path}: entries live directly in Organum/, no folders")
    if len(text.encode()) > MAX_BYTES:
        err(f"{path}: over {MAX_BYTES} bytes")
    code, problem = code_only(text)
    if problem:
        return err(f"{path}: forbidden {problem}")
    for tok in FORBIDDEN:
        if re.search(rf"(?<![A-Za-z])(?<![A-Za-z]_){tok}(?![\w'])", code):
            err(f"{path}: forbidden `{tok}`")
    if re.search(r"@\s*\[", code):
        err(f"{path}: forbidden `@[` (attributes)")
    if re.search(r"#[a-z]", code):
        err(f"{path}: forbidden `#` command")
    if re.search(r"(?<![\w'])0[xXbBoO]", code):
        err(f"{path}: forbidden non-decimal number")
    plain = re.findall(r"(?m)^import (\S+)$", code)
    if len(plain) != len(re.findall(r"(?<![A-Za-z])import(?![\w'])", code)):
        err(f"{path}: every import is a line of its own, `import Organum.X`")
    for m in plain:
        if not re.fullmatch(r"Organum\.\w+", m):
            err(f"{path}: imports {m}; only Organum.* allowed")


def entries():
    """One dict per file ("module" without "name") and per declaration."""
    out = subprocess.run(
        ["lake", "env", "lean", "--run", "scripts/Entries.lean", *modules()],
        capture_output=True,
        text=True,
    )
    if out.returncode:  # e.g. two files declare one name, so they cannot be imported together
        print("::error::Entries.lean failed: " + one_line(out.stderr + out.stdout))
        sys.exit(1)
    return [json.loads(line) for line in out.stdout.splitlines() if line.strip()]


def changed():
    """(status, path) for every file the pull request changes."""
    out = subprocess.run(
        ["git", "diff", "--name-status", "--no-renames", os.environ["BASE_SHA"] + "...HEAD"],
        capture_output=True,
        text=True,
        check=True,
    ).stdout
    return [tuple(line.split("\t", 1)) for line in out.splitlines()]


def maintainers(base):
    """Logins in MAINTAINERS as of the base commit, so a PR cannot add itself."""
    out = subprocess.run(["git", "show", base + ":MAINTAINERS"], capture_output=True, text=True)
    return set(out.stdout.split())


def check_intake(e, author, today):
    name, intake = e["name"], e.get("intake") or {}
    check_day(f"{name}: entered", intake.get("entered", ""), today)
    if author != BOT and intake.get("submitter") != author:
        err(f"{name}: submitter {intake.get('submitter')!r} must be the PR author {author!r}")
    route = intake.get("route", "")
    if not re.fullmatch(WAYS, route):
        err(
            f"{name}: route {route!r} must be manual, or fetch, formaliser, run, program, "
            "instrument, person or paper with details after a colon"
        )
    if author != BOT and route.startswith(("fetch", "formaliser")):
        err(f"{name}: only the bot may add {route.split(':')[0]} entries")
    source = intake.get("source", "")
    if source != "none":
        check_source(name, source)


def check_day(what, day, today):
    """Something entered now carries today's date, give or take the time zone."""
    try:
        day = datetime.date.fromisoformat(day)
    except ValueError:
        err(f"{what} must be an ISO date, got {day!r}")
        return
    if abs((day - today).days) > 1:
        err(f"{what} {day}, today is {today} (UTC)")


def check_source(name, source):
    """Rule 5: the lake has what the record came from."""
    if not re.fullmatch(r"sha256:[0-9a-f]{64}", source):
        err(f"{name}: source must be none or sha256:<64 hex>, got {source!r}")
        return
    if not os.environ.get("LAKE_URL"):
        print(f"::warning::{name}: LAKE_URL unset, source not checked against the lake")
        return
    url = os.environ["LAKE_URL"].rstrip("/") + "/" + urllib.parse.quote(source)
    try:
        urllib.request.urlopen(urllib.request.Request(url, method="HEAD"), timeout=30)
    except Exception as x:  # whatever went wrong, the source was not seen there
        err(f"{name}: source {source} not in the lake ({x})")


def check_retraction(e, by_name, author, today):
    """A mark says why, who and when, and what replaces the record, if anything does.
    Without an author, as on the main branch, the day isn't compared with today."""
    name = e["name"]
    if not e.get("reason", "").strip():
        err(f"{name}: say why the record is wrong, in `reason`")
    if author:
        check_day(f"{name}: day", e.get("day", ""), today)
    if not e.get("who") or author not in (None, BOT, e["who"]):
        err(f"{name}: who {e.get('who')!r} must be the PR author {author!r}")
    new = e.get("replacement")
    if new and (new == e.get("retracts") or not is_record(by_name, new)):
        err(f"{name}: replacement {new!r} is not another record")


def is_record(by_name, name):
    return by_name.get("Organum." + name, {}).get("kind") == "record"


def check_declaration(e, by_name, author, today):
    """Rule 4 for one declaration. `author` is None where nobody's pull request is checked."""
    name = e["name"]
    if not name.startswith("Organum."):
        err(f"{name}: put every declaration in the namespace Organum")
    if e["kind"] == "record":
        want = record_name(e)
        if short(e) != want:
            err(f"{name}: a record is named by its hash: {want} (run check.py name)")
        if author is not None:
            check_intake(e, author, today)
    elif re.fullmatch(RECORD, short(e)):
        err(f"{name}: names like R + 32 hex are kept for records")
    if e["kind"] == "retraction":
        if not is_record(by_name, e.get("retracts", "")):
            err(f"{name}: retracts {e.get('retracts')!r}, which is not a record")
        check_retraction(e, by_name, author, today)


def files_to_check(base, author):
    """Rule 3, append-only. Gives the entries this pull request adds, and the rules it changes."""
    maintainer = author in maintainers(base)
    out = set()
    for status, path in changed():
        if re.fullmatch(RULES, path) or not path.startswith("Organum/"):
            if not maintainer:
                err(f"{path}: only maintainers (MAINTAINERS) may change files other than entries")
            if path != CORE and path.startswith("Organum/") and status != "D":
                out.add(path)
        elif status != "A":
            err(f"{path}: merged entries are permanent (status {status}); add a new entry instead")
        else:
            out.add(path)
    return out


def text():
    """Before any build: nothing in any entry may run while Lean reads it."""
    for path in all_but_core():
        shape(path)
    report_errors()
    sys.exit(1 if errors else 0)


def all_but_core():
    return [path for f in entry_files() if (path := "Organum/" + f) != CORE]


def has_core(commit):
    found = subprocess.run(["git", "cat-file", "-e", f"{commit}:{CORE}"], stderr=subprocess.DEVNULL)
    return found.returncode == 0


def check():
    if not os.path.isfile(CORE):
        err(f"{CORE} missing")
    base = os.environ.get("BASE_SHA")
    author = (
        None  # of the pull request. There is none on main, nor for the one that first adds Core
    )
    added = set(all_but_core())
    if base and has_core(base):
        author = os.environ.get("PR_AUTHOR", "")
        added = files_to_check(base, author)
    for path in sorted(added):
        shape(path)
    found = entries()
    by_name = {e["name"]: e for e in found if "name" in e}
    for e in found:
        for x in e.get("errors", []):
            err(f"{e.get('name', e['module'])}: {x}")
    today = datetime.datetime.now(datetime.UTC).date()
    for e in found:
        path = path_of(e)
        if path not in added:
            continue
        if "name" in e:
            check_declaration(e, by_name, author, today)
        elif author is not None and e["intake"] and not re.fullmatch(RULES, path):
            check_intake({**e, "name": e["module"]}, author, today)  # the file's own intake
    report_errors()
    print(f"{len(by_name)} declarations, {len(added)} files checked, {len(errors)} errors")
    sys.exit(1 if errors else 0)


def name(path):
    """Rename every record in a file to its hash name, throughout the file."""
    text = Path(path).read_text(encoding="utf-8")
    for e in entries():
        if e.get("kind") == "record" and path_of(e) == path and short(e) != record_name(e):
            print(f"{short(e)} -> {record_name(e)}")
            text = re.sub(rf"\b{short(e)}\b", record_name(e), text)
    Path(path).write_text(text, encoding="utf-8")


def certificates():
    """Every claim's certificate; records with a retraction are flagged, not removed."""
    es = entries()
    retracted = {"Organum." + e["retracts"]: e["name"] for e in es if e.get("kind") == "retraction"}
    certs = {
        e["name"]: {
            "axioms": e["axioms"],
            "records": e["records"],
            "definitions": e["words"],
            "retracted": {r: retracted[r] for r in e["records"] if r in retracted},
        }
        for e in es
        if e.get("kind") == "claim"
    }
    print(json.dumps(certs, indent=2))


if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "text":
        text()
    elif cmd == "check":
        check()
    elif cmd == "name":
        name(sys.argv[2])
    elif cmd == "certificates":
        certificates()
    else:
        sys.exit(__doc__)
