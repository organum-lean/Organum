# Organum

Organum is a Lean 4 library for making claims about the world that a machine can check.
Observations enter as dated, sourced records. Claims are theorems about those records.
Lean's kernel checks every proof, so a claim is true of its records and definitions,
and only a wrong record can make it false about the world.

## Why
AI can now prove mathematics because Lean checks the proofs. Science has no such checker.
Organum supplies one: the "axioms" are observations, and every step from them is proved.
What can't be proved (whether a record matches its source, whether a new case is like
the data) is named and measured instead of hidden.

## What's in it
- `Organum/Core.lean` — the few definitions everything rests on: Record, Word, Frame,
  Claim, Certificate, Pollution, and the reading rule. Small on purpose; read it first.
- `Organum/Words/` — the shared vocabulary (append-only; published words never change).
- `Organum/Records/` — observations, each with source, date and how it came in.
- `Organum/Claims/` — proved results over records and frames.

## Use it
Add to your `lakefile.toml`:
    [[require]]
    name = "organum"
    git = "https://github.com/organum-lean/organum"
    rev = "<pinned commit>"
Then `import Organum` and state claims over its records.

## Contribute
New words, records and frames arrive as pull requests. CI builds everything and
lists the axioms each claim uses. Records must give their source and date;
a record that misstates either is pollution and is removed.
Public submissions at scale go through the Organum server (separate repo).

## Paper
Lewis (2027), *Organum: ...* — arXiv link. Its code: organum-lean/organum-paper.

## Licence
Apache-2.0
