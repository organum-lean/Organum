/-!
# Organum.Core

The few definitions every entry rests on. Core Lean only, no imports.

Core fixes only how things come in and what a claim rests on. What a record
holds (numbers, text, times, frames, anything) is left to contributors: a
record is a value of any type with its `Intake`, and the words that describe
values are ordinary entries, which anyone can improve on.
-/

namespace Organum

/-- how an entry came in. -/
structure Intake where
  source    : String   -- fingerprint of what it came from, `sha256:<hex>`, or "none"
  entered   : String   -- ISO day on which it was entered
  route     : String   -- a way in, alone or with details after a colon: "manual", "fetch:<where>", "run:<program>"
  submitter : String   -- tag of who entered it
  deriving Repr, DecidableEq

/-- a recorded value of any type, with how it came in. -/
structure Record (α : Type u) where
  value  : α
  intake : Intake

/-- that somebody said that a challenge asks for what its words say. -/
structure Certification where
  challenge   : String   -- the challenge's name
  fingerprint : String   -- of its words, its Lean and its limits
  who         : String   -- tag of who said it
  day         : String   -- ISO day on which they did
  deriving Repr, DecidableEq

/-- what a proved claim rests on besides the kernel: its axioms, the records it
    reaches, the definitions its statement uses, and, for an answer, the
    challenges it meets. Worked out from the proof, never typed. -/
structure Certificate where
  axioms      : List String
  records     : List String
  definitions : List String
  answers     : List Certification := []

/-- a note that a record is wrong, with the reason. Nothing is deleted:
    every certificate that lists the record shows the retraction. -/
structure Retraction where
  record      : String   -- the retracted record's name within `Organum`
  reason      : String
  who         : String   -- tag of who says so
  day         : String   -- ISO day on which they did
  replacement : Option String := none   -- the corrected record's name, if there is one
  deriving Repr, DecidableEq

end Organum
