#!/bin/bash
# Checks the checks: a toy pull request passes and its certificate lists exactly
# its toy record; planted faults each turn the checks red. Runs on a scratch copy.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
TODAY=$(date -u +%F); ME=tester; fails=0
T=$(mktemp -d); cp -r "$ROOT/." "$T"; cd "$T"; rm -rf .git
echo maint > MAINTAINERS; git init -q; git -c user.name=t -c user.email=t@t commit -qm base --allow-empty; git add -A
git -c user.name=t -c user.email=t@t commit -qm base
INT="{ source := \"none\", entered := \"$TODAY\", route := \"manual\", submitter := \"$ME\" }"

entry () {  # entry FILE BODY: an entry file importing Core and whatever follows
  printf 'import Organum.Core\n%s\n\nnamespace Organum\n\n%s\n\nend Organum\n' "${3:-}" "$2" > "Organum/$1.lean"; }

run () {  # run EXPECT LABEL [AUTHOR]: commit, build, check against the last base
  git add -A; git -c user.name=t -c user.email=t@t commit -qm "$2"
  if lake build -q >/dev/null 2>&1 && BASE_SHA=$BASE PR_AUTHOR=${3:-$ME} \
       python3 scripts/check.py check >/tmp/out 2>&1; then got=pass; else got=fail; fi
  if [ "$got" = "$1" ]; then echo "ok   $2 ($got) $(grep -m1 -o "error::.*" /tmp/out)"; else echo "FAIL $2: expected $1, got $got"; cat /tmp/out; fails=1; fi
  git reset -q --hard "$BASE"; git clean -qfd Organum scripts; }

# 1. a toy pull request: record, word, claim and retraction
BASE=$(git rev-parse HEAD)
sed "s/TODAY/$TODAY/; s/AUTHOR/$ME/" test/R.lean > /tmp/R.lean
REC=$(python3 scripts/check.py name /tmp/R.lean)
sed -E "s/\bR\b/$REC/g" /tmp/R.lean > "Organum/$REC.lean"
entry ObsCount "/-- number of observations in a block. -/
def ObsCount (b : Block) : Nat := b.obs.length
/-- intake. -/
def ObsCount_intake : Intake := $INT"
entry toy_has_three "/-- the toy block holds three observations. -/
theorem toy_has_three : ObsCount $REC = 3 := by decide
/-- intake. -/
def toy_has_three_intake : Intake := $INT" "import Organum.ObsCount
import Organum.$REC"
entry "Retract_$REC" "/-- retracted. -/
def Retract_$REC : Retraction := { record := \"$REC\", reason := \"test fixture\" }
/-- intake. -/
def Retract_${REC}_intake : Intake := $INT" "import Organum.$REC"
git add -A; git -c user.name=t -c user.email=t@t commit -qm toy
lake build -q >/dev/null 2>&1
if BASE_SHA=$BASE PR_AUTHOR=$ME python3 scripts/check.py check >/tmp/out 2>&1; then echo "ok   toy entries pass"
else echo "FAIL toy entries"; cat /tmp/out; fails=1; fi
want="[\"Organum.$REC\"]"
got=$(python3 scripts/check.py certificates | python3 -c 'import json,sys; c=json.load(sys.stdin)["Organum.toy_has_three"]; print(json.dumps(c["blocks"]), bool(c["retracted"]))')
if [ "$got" = "$want True" ]; then echo "ok   certificate lists exactly the toy record, flagged retracted"
else echo "FAIL certificate: $got"; fails=1; fi
BASE=$(git rev-parse HEAD)   # the toy entries are now "merged"

# 2. planted faults, each alone on top of the merged toy entries
W="/-- w. -/
def Bad : Nat := 1
/-- intake. -/
def Bad_intake : Intake := $INT"
entry Bad "${W/:= 1/:= sorry}";                     run fail "sorry"
entry Bad "$W
#eval 1";                                           run fail "#eval"
entry Bad "${W/def Bad :/@[simp] def Bad :}";       run fail "attribute"
entry Bad "$W" "import Lean";                       run fail "import outside Organum"
entry Bad "$W
def Extra : Nat := 2";                              run fail "second public declaration"
entry Bad "${W/\"$ME\"/\"someone\"}";               run fail "submitter is not the PR author"
entry Bad "${W/\"manual\"/\"fetch:openalex\"}";     run fail "fetch route without the bot"
entry bad_word "${W//Bad/bad_word}";                run fail "word with a claim's name"
echo "-- x" >> Organum/ObsCount.lean;               run fail "edit of a merged entry"
rm "Organum/Retract_$REC.lean";                     run fail "deletion of a merged entry"
cp "Organum/$REC.lean" Organum/R0000000000000000.lean
sed -i "s/$REC/R0000000000000000/g" Organum/R0000000000000000.lean;  run fail "record not named by its hash"
echo x > scripts/extra.txt;                         run fail "non-entry file from a non-maintainer"
echo x > scripts/extra.txt;                         run pass "non-entry file from a maintainer" maint
entry Good "${W//Bad/Good}";                        run pass "a good word"

rm -rf "$T"; exit $fails
