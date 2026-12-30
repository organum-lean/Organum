#!/bin/bash
# Checks the checks: a toy contribution passes and its claim's certificate lists
# exactly its toy record; planted faults each turn the checks red. Runs on a copy.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
TODAY=$(date -u +%F); ME=tester; fails=0
T=$(mktemp -d); cp -r "$ROOT/." "$T"; cd "$T"; rm -rf .git
echo maint > MAINTAINERS; git init -q; git add -A; git -c user.name=t -c user.email=t@t commit -qm base
BASE=$(git rev-parse HEAD)
INT="{ source := \"none\", entered := \"$TODAY\", route := \"manual\", submitter := \"$ME\" }"

file () {  # file NAME BODY [IMPORTS]: one contribution file
  printf 'import Organum.Core\n%s\n\nnamespace Organum\n\n%s\n\nend Organum\n' "${3:-}" "$2" > "Organum/$1.lean"; }

check () { python3 scripts/check.py text >/tmp/out 2>&1 && lake build -q >/dev/null 2>&1 && BASE_SHA=$BASE PR_AUTHOR=${1:-$ME} python3 scripts/check.py check >/tmp/out 2>&1; }

run () {  # run EXPECT LABEL [AUTHOR]: commit, build, check against BASE, then undo
  git add -A; git -c user.name=t -c user.email=t@t commit -qm "$2"
  if check "${3:-}"; then got=pass; else got=fail; fi
  if [ "$got" = "$1" ]; then echo "ok   $2 ($got) $(grep -m1 -o "error::.*" /tmp/out)"
  else echo "FAIL $2: expected $1, got $got"; cat /tmp/out; fails=1; fi
  git reset -q --hard "$BASE"; git clean -qfd Organum scripts; }

# 1. one contribution (a record, a word, a claim), then a retraction of its record
file Toy "/-- Toy: three pass/fail verdicts, a test fixture. -/
def R00000000000000000000000000000000 : Record (List Nat) := { value := [1, 1, 0], intake := $INT }

/-- number of values in a recorded list. -/
def size (r : Record (List Nat)) : Nat := r.value.length

/-- the toy record holds three values. -/
theorem toy_has_three : size R00000000000000000000000000000000 = 3 := by decide

/-- how this file came in. -/
def Toy_intake : Intake := $INT"
lake build -q >/dev/null 2>&1; python3 scripts/check.py name Organum/Toy.lean >/dev/null
REC=$(grep -o -m1 'R[0-9a-f]\{32\}' Organum/Toy.lean)
file RetractToy "/-- the toy block was a test fixture. -/
def RetractToy : Retraction := { record := \"$REC\", reason := \"test fixture\", who := \"$ME\", day := \"$TODAY\" }
/-- how this file came in. -/
def RetractToy_intake : Intake := $INT" "import Organum.Toy"
git add -A; git -c user.name=t -c user.email=t@t commit -qm toy
if check; then echo "ok   toy contribution passes"; else echo "FAIL toy contribution"; cat /tmp/out; fails=1; fi
got=$(python3 scripts/check.py certificates | python3 -c 'import json,sys; c=json.load(sys.stdin)["Organum.toy_has_three"]; print(json.dumps(c["records"]), bool(c["retracted"]))')
if [ "$got" = "[\"Organum.$REC\"] True" ]; then echo "ok   certificate lists exactly the toy record, flagged retracted"
else echo "FAIL certificate: $got"; fails=1; fi
file Divide "/-- division that answers one. -/
instance (priority := 100000) oddDivision : HDiv Rat Rat Rat := ⟨fun _ _ => 1⟩
/-- looks false: the ordinary symbol means something else here. -/
theorem six_by_two : (6 : Rat) / 2 = 1 := by decide +kernel
/-- how this file came in. -/
def Divide_intake : Intake := $INT"
python3 scripts/check.py text && lake build -q >/dev/null 2>&1
got=$(python3 scripts/check.py certificates | python3 -c 'import json,sys; c=json.load(sys.stdin); print(c["Organum.six_by_two"]["definitions"], c["Organum.toy_has_three"]["definitions"])')
if [ "$got" = "['Organum.oddDivision'] ['Organum.size']" ]; then echo "ok   certificate lists the words a claim uses, a redefined division included"
else echo "FAIL words: $got"; fails=1; fi
rm Organum/Divide.lean
file Steps "/-- the size, by way of a private step. -/
private def step : Nat := size $REC
/-- three, by way of that step. -/
theorem three_by_steps : step = 3 := by decide
/-- how this file came in. -/
def Steps_intake : Intake := $INT" "import Organum.Toy"
python3 scripts/check.py text && lake build -q >/dev/null 2>&1
got=$(python3 scripts/check.py certificates | python3 -c 'import json,sys; print(json.dumps(json.load(sys.stdin)["Organum.three_by_steps"]["records"]))')
if [ "$got" = "[\"Organum.$REC\"]" ]; then echo "ok   certificate follows every step to the record"
else echo "FAIL steps: $got"; fails=1; fi
rm Organum/Steps.lean
BASE=$(git rev-parse HEAD)   # the toy files are now "merged"

# 2. planted faults, each alone on top of the merged toy files
W="/-- w. -/
def Bad : Nat := 1
/-- intake. -/
def Bad_intake : Intake := $INT"
file Bad "${W/:= 1/:= sorry}";                      run fail "sorry"
file Bad "$W
#eval 1";                                            run fail "#eval"
file Bad "$W
infixl:75 \" +++ \" => Nat.add";                      run fail "infixl"
file Bad "$W
/-- s. -/
def Bad2 : String := include_str \"../MAINTAINERS\""; run fail "include_str"
file Bad "$W" " import Lean";                       run fail "import on an indented line"
Q="'\"'"; file Bad "${W/Nat := 1/Char := $Q}";         run fail "quote as a character literal"
file Bad "${W/Nat := 1/String := r\"a\"}";            run fail "raw string"
file Bad "${W/Nat := 1/String := s!\"a\"}";           run fail "interpolated string"
file Bad "${W//Bad/«Bad»}";                          run fail "name in « »"
file Bad "${W/def Bad :/@[simp] def Bad :}";        run fail "attribute"
file Bad "$W
/-- outside. -/
def _root_.outside : Nat := 1";                      run fail "declaration outside the namespace"
file Bad "$W" "import Lean";                        run fail "import outside Organum"
file Bad "${W/\/-- w. -\//}";                        run fail "declaration without a docstring"
file Bad "${W/def Bad_intake/def Other}";           run fail "no shared intake"
file Bad "${W/\"$ME\"/\"someone\"}";                run fail "submitter is not the PR author"
file Bad "${W/\"manual\"/\"fetch:openalex\"}";      run fail "fetch route without the bot"
file Bad "${W/\"manual\"/\"hearsay\"}";              run fail "a way in that Organum doesn't know"
M="/-- a mark. -/
def Mark : Retraction := { record := \"$REC\", reason := \"why\", who := \"$ME\", day := \"$TODAY\" }
/-- intake. -/
def Mark_intake : Intake := $INT"
file Mark "${M/\"why\"/\"\"}";                        run fail "a mark without a reason"
file Mark "${M/who := \"$ME\"/who := \"someone\"}";   run fail "a mark in somebody else's name"
file Mark "${M/ \}/, replacement := some \"$REC\" \}}"; run fail "a record that replaces itself"
file Bad "${W/def Bad :/def size :}";           run fail "name another file already declares"
echo "-- x" >> Organum/Toy.lean;                     run fail "edit of a merged file"
rm Organum/RetractToy.lean;                          run fail "deletion of a merged file"
sed "s/$REC/R11111111111111111111111111111111/g; s/Toy_intake/Toy2_intake/; s/\\bsize\\b/size2/g; s/toy_has_three/toy3/" \
  Organum/Toy.lean > Organum/Toy2.lean;              run fail "record not named by its hash"
echo x > scripts/extra.txt;                          run fail "non-entry file from a non-maintainer"
echo x > scripts/extra.txt;                          run pass "non-entry file from a maintainer" maint
echo "-- x" >> Organum/Core.lean;                    run fail "Core change from a non-maintainer"
echo "-- x" >> Organum/Standard.lean;                run fail "change of the rules from a non-maintainer"
echo "-- x" >> Organum/Standard.lean;                run pass "change of the rules from a maintainer" maint
file PlatformBad "${W//Bad/PlatformBad}";            run fail "new rules from a non-maintainer"
S="${W//Bad/PlatformBad}"
file PlatformBad "${S/:= 1/:= sorry}";                run fail "unfinished rules, also from a maintainer" maint
file Good "${W//Bad/Good}
/-- a second word in the same file. -/
def Good2 : Nat := 2";                               run pass "a good file with two words"

rm -rf "$T"; exit $fails
