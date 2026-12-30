import Organum.Core

/-!
# Trust

Whose records an answer may rest on. Nobody decides that for everybody: whoever asks says it in the challenge that they
certify, and an answer that rests on any other record is refused. The tool finds the records an answer rests on, who entered
each and where it was fetched, and which AI is said to have helped; what is accepted is decided here.
-/

namespace Organum.Platform

/-- what is known of one record behind an answer. -/
structure Origin where
  /-- its name. -/
  record : String
  /-- the tag of who entered it, the fingerprint of their first public key; nothing if that was not checked. -/
  who : Option String
  /-- the public source it was fetched from, such as `clinicaltrials.gov`; nothing if it was not. -/
  source : Option String
  /-- the AIs that are said to have helped to make it. -/
  ais : List String
  deriving Repr, DecidableEq

/-- what a challenge allows: a list, or nothing if it doesn't say. -/
structure Limits where
  /-- the tags of the people whose records may be used. -/
  people : Option (List String)
  /-- the public sources that records may be fetched from. -/
  sources : Option (List String)
  /-- no AI may have helped, as far as anybody says so. -/
  noAI : Bool
  deriving Repr, DecidableEq

/-- why a value is not on a list, if there is a list and it is not. -/
def off (unknown : String) (other : String → String) : Option (List String) → Option String → Option String
  | none, _ => none
  | some _, none => some unknown
  | some l, some x => if x ∈ l then none else some (other x)

/-- why something that these AIs helped to make may not be used, if it may not. -/
def Limits.tagged (l : Limits) (what : String) (ais : List String) : Option String :=
  if l.noAI = true ∧ ais ≠ [] then some (what ++ " was made with an AI (" ++ ", ".intercalate ais ++ "), and the challenge asks for work without one") else none

/-- why a record may not be used, if it may not. -/
def Limits.refusal (l : Limits) (o : Origin) : Option String :=
  (off ("it rests on " ++ o.record ++ ", and nothing shows who entered that") (fun w => "it rests on " ++ o.record ++ ", entered by " ++ w ++ ", whose records the challenge doesn't allow") l.people o.who).or
    (off ("it rests on " ++ o.record ++ ", which was not fetched from a public source") (fun s => "it rests on " ++ o.record ++ ", fetched from " ++ s ++ ", which the challenge doesn't allow") l.sources o.source) |>.or
    (l.tagged ("it rests on " ++ o.record ++ ", which") o.ais)

/-- every reason to refuse an answer that these AIs helped to make and that rests on these records. -/
def Limits.refusals (l : Limits) (ais : List String) (os : List Origin) : List String :=
  (l.tagged "it" ais).toList ++ os.filterMap l.refusal

/-- nothing is wrong with a value only if there is no list or it is on it. -/
theorem off_none {u : String} {f : String → String} {l : Option (List String)} {x : Option String} (h : off u f l x = none) :
    ∀ ps, l = some ps → ∃ w ∈ ps, x = some w := by
  intro ps hl
  subst hl
  cases x with
  | none => simp [off] at h
  | some w => exact ⟨w, by simpa [off] using h, rfl⟩

/-- nothing is wrong with a tag only if AIs are allowed or none is named. -/
theorem tagged_none {l : Limits} {what : String} {ais : List String} (h : l.tagged what ais = none) : l.noAI = true → ais = [] := by
  intro n
  simpa [Limits.tagged, n] using h

/-- an accepted answer rests only on records of the people, and from the sources, that the challenge allows. -/
theorem accepted_means {l : Limits} {ais : List String} {os : List Origin} (h : l.refusals ais os = []) : ∀ o ∈ os,
    (∀ ps, l.people = some ps → ∃ w ∈ ps, o.who = some w) ∧ (∀ ss, l.sources = some ss → ∃ s ∈ ss, o.source = some s) := by
  intro o ho
  have h := List.filterMap_eq_nil_iff.mp (List.append_eq_nil_iff.mp h).2 o ho
  rw [Limits.refusal, Option.or_eq_none_iff, Option.or_eq_none_iff] at h
  exact ⟨off_none h.1.1, off_none h.1.2⟩

/-- if a challenge asks for work without an AI, none is named for an accepted answer or for the records it rests on. -/
theorem accepted_without_ai {l : Limits} {ais : List String} {os : List Origin} (h : l.refusals ais os = []) (n : l.noAI = true) :
    ais = [] ∧ ∀ o ∈ os, o.ais = [] := by
  have ⟨a, b⟩ := List.append_eq_nil_iff.mp h
  refine ⟨tagged_none (Option.toList_eq_nil_iff.mp a) n, fun o ho => ?_⟩
  have h := List.filterMap_eq_nil_iff.mp b o ho
  rw [Limits.refusal, Option.or_eq_none_iff] at h
  exact tagged_none h.2 n

/-- a challenge that says nothing about this refuses nothing. -/
theorem no_limits (ais : List String) (os : List Origin) : (Limits.mk none none false).refusals ais os = [] := by
  simp [Limits.refusals, Limits.refusal, Limits.tagged, off]

end Organum.Platform

/-- how this file came in. -/
def Organum.PlatformTrust_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-26", route := "manual", submitter := "Daesere" }
