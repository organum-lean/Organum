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
Organum/<Name>.lean   one entry per file: a word, a record or a claim
scripts/check.py      the checks Lean does not do itself
scripts/Entries.lean  entry index and certificates, read from the kernel
test/selftest.sh      checks the checks
```

No folders, no root import file: `lake build` builds every file in `Organum/`.
What kind an entry is comes from its type: a record is a `Block`, a claim is a
`theorem`, anything else is a word.

Large sources (papers, tables, images) live in the lake, a store where each object is
named `sha256:<hex>` of its bytes. Git holds only the hash, in the entry's `Intake`.

## Add an entry

One file, `Organum/<Name>.lean`, with one public declaration and a docstring:

```lean
import Organum.Core          -- and any entries you use

namespace Organum

/-- what the word means. -/
def MyWord (b : Block) : Nat := b.obs.length

/-- how it came in. -/
def MyWord_intake : Intake :=
  { source := "none", entered := "2026-12-19", route := "manual", submitter := "<your GitHub login>" }

end Organum
```

- **Word**: `UpperCamelCase`, with `<Name>_intake`.
- **Claim**: a `theorem` named in `snake_case`, with `<Name>_intake`.
- **Record**: a `def R : Block` with its `intake` field filled. Write it with the name
  `R`, run `python3 scripts/check.py name Organum/R.lean`, then rename the file and the
  name `R` in it (`sed -E 's/\bR\b/<name>/g'`) to the name printed: `R` + 16 hex of the
  file's hash.
- **Retraction**: `def Retract_<record> : Retraction`, with `<Name>_intake`. Nothing is
  deleted; every certificate that uses the record shows the retraction.

Helpers go in the same file as `private` lemmas. `entered` is the day it merges (UTC),
`submitter` your login, `route` `manual`. A record added directly by a person has
`warrant := .asserted`; fetched and formalised records come through the website's bot.

## Rules (CI, the only gate)

1. Builds with the pinned toolchain, in Lean's sandbox (`lake check`).
2. Every declaration's axioms are within `propext`, `Classical.choice`, `Quot.sound`.
3. Append-only: a pull request only adds files under `Organum/`. A better word is a
   new word plus a bridge theorem. Only logins in `MAINTAINERS` may change other files.
4. Shape: one public declaration with a docstring, under 100 KB, imports only
   `Organum.*`, and no code that runs at build time (`#eval`, `macro`, `elab`,
   `set_option`, attributes, `sorry`, `native_decide`, ...): nobody reviews, so building
   the library must never run a stranger's code. Names and `Intake` as above.
5. Every `Intake.source` other than `none` exists in the lake.

Pull requests that pass are merged automatically. There are no human reviewers.

## Use it

```toml
[[require]]
name = "organum"
git = "https://github.com/organum-lean/Organum"
rev = "<tag>"
```

Then `import Organum.<Name>` for the entries you use. `python3 scripts/check.py
certificates` lists, for each claim, its axioms and the records it rests on.

## Licence

Code: Apache-2.0 (`LICENSE`). Organum's own records: CC-BY 4.0. Objects in the lake keep their
source's licence.
