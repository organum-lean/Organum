#!/usr/bin/env python3
"""Organum's checks (build spec section 5) that Lean does not already do.
`lake check` (run first by CI) builds in a sandbox, replays every
declaration through the kernel and rejects axioms beyond the standard three.
No dependencies beyond Python 3.

  check.py text          the text rules alone; run by CI before anything is built
  check.py check         all rules; run by CI after `lake check`
  check.py name FILE     rename the records in FILE to their hash names (build first)
  check.py certificates  print every claim's certificate as JSON

Environment for `check` (set by CI on pull requests; leave unset elsewhere):
  BASE_SHA        compare against this commit (append-only, intake rules)
  PR_AUTHOR       GitHub login of the pull request's author
  LAKE_URL        public base URL of the lake; objects are at LAKE_URL/<hash>
"""
import datetime, functools, json, os, re, subprocess, sys, urllib.parse, urllib.request
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fingerprint

BOT = "organum-bot[bot]"
MAX_BYTES = 100_000
FORBIDDEN = ["axiom", "sorry", "native_decide", "run_cmd", "run_tac", "run_elab",
             "run_meta", "by_elab", "elab", "macro", "syntax", "notation", "initialize",
             "unsafe", "extern", "implemented_by", "set_option", "attribute",
             "macro_rules", "elab_rules", "builtin_initialize", "declare_syntax_cat",
             "infix", "infixl", "infixr", "prefix", "postfix", "notation3", "simproc",
             "include_str", "include_bytes", "load_dynlib", "dbg_trace"]
RECORD = r"R[0-9a-f]{32}"
WAYS = r"manual|(fetch|formaliser|run|program|instrument|person|paper):\s?\S.*"      # as in Organum/Standard.lean

RULES = r"Organum/(Core|Standard|Principles|Platform\w*)\.lean"      # the rules themselves. They aren't entries: maintainers change them, and all else is checked alike

errors = []
def err(msg): errors.append(msg)

def record_name(e):
    """R + first 32 hex of the record's fingerprint (fingerprint.py), which leaves its own name out, so the name
    does not depend on itself."""
    return "R" + exported().record(e["name"], e["doc"])[:32]

@functools.lru_cache(maxsize=None)
def exported():
    """What the built files declare, as data."""
    out = subprocess.run(["lake", "env", "lean", "--run", "scripts/Export.lean", *("Organum." + f[:-5] for f in entry_files())],
                         capture_output=True, text=True, encoding="utf-8")
    if out.returncode: sys.exit("::error::Export.lean failed: " + (out.stderr + out.stdout).strip().replace("\n", " "))
    return fingerprint.Data([out.stdout])

def short(e): return e["name"].rsplit(".", 1)[-1]
def path_of(e): return "Organum/" + e["module"][len("Organum."):] + ".lean"

def code_only(text):
    """(code, problem): the text with comments and strings blanked out. Forms this
    simple reading does not cover (raw and interpolated strings, « » names, a quote as a
    character literal) are a problem, never a guess."""
    out, i, n = [], 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if two == "/-":
            if text[i:i + 4] in ("/--/", "/-!/"): return "", "unclear comment `/--/`"
            depth, i = 1, i + 2
            while i < n and depth:
                step = {"/-": 1, "-/": -1}.get(text[i:i + 2], 0)
                depth, i = depth + step, i + (2 if step else 1)
            out.append(" ")
        elif two == "--":
            while i < n and text[i] != "\n": i += 1
        elif text[i] == '"':
            before = "".join(out[-200:])
            word = re.search(r"[\w'.]*$", before.rstrip("#"))[0]
            if before.endswith(("'", "'\\")): return "", "quote in a character literal (use a string or Char.ofNat 34)"
            if before.rstrip().endswith("!"): return "", "interpolated string"
            if word.endswith("r") and not re.fullmatch(r"[A-Za-z_]{2,}", word): return "", "raw string"
            i += 1
            while i < n and text[i] != '"': i += 2 if text[i] == "\\" else 1
            i += 1; out.append('""')
        elif text[i] in "«»": return "", "name in « »"
        else: out.append(text[i]); i += 1
    return "".join(out), None

def entry_files():
    return sorted(f for f in os.listdir("Organum") if f.endswith(".lean"))

def shape(path):
    """Rule 4, from the text: size, imports, nothing that runs at build time."""
    stem, text = path[len("Organum/"):-len(".lean")], open(path, encoding="utf-8").read()
    if "/" in stem: err(f"{path}: entries live directly in Organum/, no folders")
    if len(text.encode()) > MAX_BYTES: err(f"{path}: over {MAX_BYTES} bytes")
    code, problem = code_only(text)
    if problem: return err(f"{path}: forbidden {problem}")
    for tok in FORBIDDEN:
        if re.search(rf"(?<![A-Za-z])(?<![A-Za-z]_){tok}(?![\w'])", code): err(f"{path}: forbidden `{tok}`")
    if re.search(r"@\s*\[", code): err(f"{path}: forbidden `@[` (attributes)")
    if re.search(r"#[a-z]", code): err(f"{path}: forbidden `#` command")
    if re.search(r"(?<![\w'])0[xXbBoO]", code): err(f"{path}: forbidden non-decimal number")
    plain = re.findall(r"(?m)^import (\S+)$", code)
    if len(plain) != len(re.findall(r"(?<![A-Za-z])import(?![\w'])", code)):
        err(f"{path}: every import is a line of its own, `import Organum.X`")
    for m in plain:
        if not re.fullmatch(r"Organum\.\w+", m): err(f"{path}: imports {m}; only Organum.* allowed")

def entries():
    """One dict per file ("module" without "name") and per declaration."""
    mods = ["Organum." + f[:-5] for f in entry_files()]
    out = subprocess.run(["lake", "env", "lean", "--run", "scripts/Entries.lean", *mods],
                         capture_output=True, text=True)
    if out.returncode:   # e.g. two files declare one name, so they cannot be imported together
        print("::error::Entries.lean failed: " + (out.stderr + out.stdout).strip().replace("\n", " "))
        sys.exit(1)
    return [json.loads(l) for l in out.stdout.splitlines() if l.strip()]

def changed():
    """(status, path) for every file the pull request changes."""
    out = subprocess.run(["git", "diff", "--name-status", "--no-renames", os.environ["BASE_SHA"] + "...HEAD"],
                         capture_output=True, text=True, check=True).stdout
    return [tuple(l.split("\t", 1)) for l in out.splitlines()]

def maintainers(base):
    """Logins in MAINTAINERS as of the base commit, so a PR cannot add itself."""
    out = subprocess.run(["git", "show", base + ":MAINTAINERS"], capture_output=True, text=True)
    return set(out.stdout.split())

def check_intake(e, author, today):
    name, it = e["name"], e.get("intake") or {}
    try:
        day = datetime.date.fromisoformat(it.get("entered", ""))
        if abs((day - today).days) > 1: err(f"{name}: entered {day}, today is {today} (UTC)")
    except ValueError:
        err(f"{name}: entered must be an ISO date, got {it.get('entered')!r}")
    if author != BOT and it.get("submitter") != author:
        err(f"{name}: submitter {it.get('submitter')!r} must be the PR author {author!r}")
    route = it.get("route", "")
    if not re.fullmatch(WAYS, route):
        err(f"{name}: route {route!r} must be manual, or fetch, formaliser, run, program, instrument, person or paper with details after a colon")
    if author != BOT:
        if route.startswith(("fetch", "formaliser")): err(f"{name}: only the bot may add {route.split(':')[0]} entries")
    src = it.get("source", "")
    if src != "none":
        if not re.fullmatch(r"sha256:[0-9a-f]{64}", src):
            err(f"{name}: source must be none or sha256:<64 hex>, got {src!r}")
        elif not os.environ.get("LAKE_URL"):
            print(f"::warning::{name}: LAKE_URL unset, source not checked against the lake")
        else:   # rule 5
            url = os.environ["LAKE_URL"].rstrip("/") + "/" + urllib.parse.quote(src)
            try: urllib.request.urlopen(urllib.request.Request(url, method="HEAD"), timeout=30)
            except Exception as x: err(f"{name}: source {src} not in the lake ({x})")

def check_retraction(e, by_name, author, today):
    """A mark says why, who and when, and what replaces the record, if anything does."""
    if not e.get("reason", "").strip(): err(f"{e['name']}: say why the record is wrong, in `reason`")
    try:
        if author and abs((datetime.date.fromisoformat(e.get("day", "")) - today).days) > 1: err(f"{e['name']}: day {e['day']}, today is {today} (UTC)")
    except ValueError: err(f"{e['name']}: day must be an ISO date, got {e.get('day')!r}")
    if not e.get("who") or author not in (None, BOT, e["who"]): err(f"{e['name']}: who {e.get('who')!r} must be the PR author {author!r}")
    new = e.get("replacement")
    if new and (new == e.get("retracts") or by_name.get("Organum." + new, {}).get("kind") != "record"):
        err(f"{e['name']}: replacement {new!r} is not another record")

def text():
    """Before any build: nothing in any entry may run while Lean reads it."""
    for f in entry_files():
        if f != "Core.lean": shape("Organum/" + f)
    for x in errors: print("::error::" + x)
    sys.exit(1 if errors else 0)

def check():
    if not os.path.isfile("Organum/Core.lean"): err("Organum/Core.lean missing")
    files = ["Organum/" + f for f in entry_files() if f != "Core.lean"]
    base = os.environ.get("BASE_SHA")
    added = set(files)
    bootstrap = base and subprocess.run(["git", "cat-file", "-e", base + ":Organum/Core.lean"],
                                       stderr=subprocess.DEVNULL).returncode
    author = os.environ.get("PR_AUTHOR", "")
    if base and not bootstrap:   # rule 3, append-only (from the first PR that adds Core on)
        maintainer = author in maintainers(base)
        added = set()
        for status, path in changed():
            if re.fullmatch(RULES, path) or not path.startswith("Organum/"):
                if not maintainer: err(f"{path}: only maintainers (MAINTAINERS) may change files other than entries")
                if path != "Organum/Core.lean" and path.startswith("Organum/") and status != "D": added.add(path)
            elif status != "A": err(f"{path}: merged entries are permanent (status {status}); add a new entry instead")
            else: added.add(path)
    for path in sorted(added): shape(path)
    es = entries()
    by_name = {e["name"]: e for e in es if "name" in e}
    for e in es:
        for x in e.get("errors", []): err(f"{e.get('name', e['module'])}: {x}")
    today = datetime.datetime.now(datetime.timezone.utc).date()
    for e in es:
        if path_of(e) not in added: continue
        if "name" not in e:   # the file: its shared Intake
            if base and not bootstrap and e["intake"] and not re.fullmatch(RULES, path_of(e)): check_intake(dict(e, name=e["module"], kind="file"), author, today)
            continue
        if not e["name"].startswith("Organum."):
            err(f"{e['name']}: put every declaration in the namespace Organum")
        if e["kind"] == "record":
            want = record_name(e)
            if short(e) != want: err(f"{e['name']}: a record is named by its hash: {want} (run check.py name)")
            if base and not bootstrap: check_intake(e, author, today)
        elif re.fullmatch(RECORD, short(e)):
            err(f"{e['name']}: names like R + 32 hex are kept for records")
        if e["kind"] == "retraction":
            target = by_name.get("Organum." + e.get("retracts", ""))
            if not target or target["kind"] != "record":
                err(f"{e['name']}: retracts {e.get('retracts')!r}, which is not a record")
            check_retraction(e, by_name, author if base and not bootstrap else None, today)
    for x in errors: print("::error::" + x)
    print(f"{len(by_name)} declarations, {len(added)} files checked, {len(errors)} errors")
    sys.exit(1 if errors else 0)

def name(path):
    """Rename every record in a file to its hash name, throughout the file."""
    text = open(path, encoding="utf-8").read()
    for e in entries():
        if e.get("kind") == "record" and path_of(e) == path and short(e) != record_name(e):
            print(f"{short(e)} -> {record_name(e)}")
            text = re.sub(rf"\b{short(e)}\b", record_name(e), text)
    open(path, "w", encoding="utf-8").write(text)

def certificates():
    """Every claim's certificate; records with a retraction are flagged, not removed."""
    es = entries()
    retracted = {"Organum." + e["retracts"]: e["name"] for e in es if e.get("kind") == "retraction"}
    certs = {e["name"]: {"axioms": e["axioms"], "records": e["records"], "definitions": e["words"],
                         "retracted": {r: retracted[r] for r in e["records"] if r in retracted}}
             for e in es if e.get("kind") == "claim"}
    print(json.dumps(certs, indent=2))

if __name__ == "__main__":
    cmd = sys.argv[1] if len(sys.argv) > 1 else ""
    if cmd == "text": text()
    elif cmd == "check": check()
    elif cmd == "name": name(sys.argv[2])
    elif cmd == "certificates": certificates()
    else: sys.exit(__doc__)
