# Organum

Organum is a Lean 4 library for claims about the world that a machine can check.
Observations enter as dated, sourced records. Claims are theorems about those records.
Lean's kernel checks every proof, so a claim is true of its records and definitions,
and only a wrong record can make it false about the world.

Observations are `def`s with provenance, never `axiom`s. One reading rule carries a
theorem to the world and is never a premise: if the records are accurate, and the case
is like the frame, what holds of the frame holds of the case.

## Layout

```
Organum/Core.lean     the few definitions everything rests on; read it first
Organum/Standard.lean the rules that every program shares: answers, corrections, keys
Organum/Principles.lean  the five principles behind them, and what is proved from them
Organum/Platform*.lean   the rules of our own tool
                      (maintainers change these files of rules; they aren't entries)
Organum/<Name>.lean   one contribution per file: any number of words, records
                      and claims, sharing one Intake
scripts/check.py      the checks Lean does not do itself
scripts/Entries.lean  entry index and certificates, read from the kernel
test/selftest.sh      checks the checks
```

No folders, no root import file: `lake build` builds every file in `Organum/`.
What kind a declaration is comes from its type: a record is a `Record α` (a value
of any type with its `Intake`), a claim is a `theorem`, anything else is a word.
Core fixes nothing else: how observations, times, frames or text are represented is up
to contributors, as ordinary words that anyone can improve on. A paper, for example, is one file: its words, its
records and its claims, with its text in the lake.

Large sources (papers, tables, images) live in the lake, a store where each object is
named `sha256:<hex>` of its bytes. Git holds only the hash, in an `Intake`.

## Add a contribution

One new file, `Organum/<Name>.lean`. Every declaration in it has a docstring; helpers
can be `private`. The file has one `<Name>_intake` saying how it came in:

```lean
import Organum.Core          -- and any files you use

namespace Organum

/-- three pass/fail verdicts. -/
def R0000000000000000 : Record (List Nat) :=
  { value := [1, 1, 0],
    intake := { source := "none", entered := "2026-12-19", route := "manual", submitter := "<login>" } }

/-- number of values in a recorded list. -/
def size (r : Record (List Nat)) : Nat := r.value.length

/-- the record holds three values. -/
theorem my_three : size R0000000000000000 = 3 := by decide

/-- how this file came in. -/
def MyName_intake : Intake :=
  { source := "none", entered := "2026-12-19", route := "manual", submitter := "<login>" }

end Organum
```

- **Records** are named by their hash: write each with any placeholder `R` + 32 hex
  digits, run `lake build` then `python3 scripts/check.py name Organum/<Name>.lean`,
  which renames them throughout the file. The hash covers the record's words, its value,
  how it came in and the types it uses, as `scripts/fingerprint.py` says, so the name
  says exactly what was recorded.
- **Retraction**: a declaration of type `Retraction` naming a record, with the reason, who
  says so and when, and the record that replaces it, if there is one. Nothing is
  deleted; every certificate that uses the record shows the retraction.
- Names are first come, first served: CI fails if two files declare the same name.

`entered` is the day it is entered (UTC), `submitter` your login here, `route` `manual` or
another way in that `Organum/Standard.lean` lists.
Fetched and formalised records (`fetch:` and `formaliser:` routes) come through the
website's bot.

## Rules (CI, the only gate)

1. Builds with the pinned toolchain, in Lean's sandbox (`lake check`).
2. Every declaration's axioms are within `propext`, `Classical.choice`, `Quot.sound`.
3. Append-only: a pull request only adds files under `Organum/`. A better word is a
   new word plus a bridge theorem. Only logins in `MAINTAINERS` may change Core or
   files outside `Organum/`.
4. Shape: every declaration has a docstring, the file has its `Intake`, is under
   100 KB, imports only `Organum.*`, and has no code that runs at build time (`#eval`,
   `macro`, `elab`, `set_option`, attributes, `sorry`, `native_decide`, ...) or that the
   text check does not read (raw or interpolated strings, « » names): nobody
   reviews, so building the library must never run a stranger's code. This rule is
   checked before anything is built.
5. Every `Intake.source` other than `none` exists in the lake.

This library takes no entries from others yet. People publish in repositories of their own, with
[organum-tool](https://github.com/organum-lean/organum-tool), where a maker is known by a key. The check here still goes by
GitHub logins, and that changes to keys before the library opens.

## Use it

```toml
[[require]]
name = "organum"
git = "https://github.com/organum-lean/Organum"
rev = "<tag>"
```

Then `import Organum.<Name>` for the entries you use. `python3 scripts/check.py
certificates` lists, for each claim, its axioms, the records it rests on, and the
definitions and instances outside Core that its statement uses.

## Licence

Code: Apache-2.0 (`LICENSE`). Organum's own records: CC-BY 4.0. Objects in the lake keep their
source's licence.
