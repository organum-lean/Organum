import Organum.Standard
import Organum.PlatformTrust

/-!
# Decide

The last step before the tool says that an answer is accepted, and the same step whenever it checks the project again. `certify` lists what a
proof rests on, and `decided` says whether an answer with that list is accepted. `accepted_follows_the_rules` says what is so when it is.

A search through a proof could miss something, so nobody has to trust it: `certify` looks at what the search found, and gives no
certificate unless everything that is used by something on the list is on the list too.

Taken on trust, since Lean can't see it: that Lean's kernel accepted the proof; that `uses` names everything a declaration uses, as it was
read from the compiled files, and that `isRecord` and `isAxiom` were read rightly there; what was found about who entered a record and which
are marked as wrong; that a fingerprint is of what it says it is; that the tool says what it is told here; and that this file was compiled rightly.
-/

namespace Organum.Platform

open Standard

/-! ## Listing what a proof rests on -/

/-- something leads to another through what each uses, in any number of steps. -/
inductive Leads {α : Type} (uses : α → List α) : α → α → Prop
  | self (n : α) : Leads uses n n
  | step {n m k : α} : m ∈ uses n → Leads uses m k → Leads uses n k

/-- what is read from the compiled files about each declaration. -/
structure Reading (α : Type) where
  /-- what it uses itself. -/
  uses : α → List α
  isAxiom : α → Bool
  isRecord : α → Bool
  name : α → String

/-- what a search found, as a list, with a quick way to ask whether something is on it that never says so wrongly. -/
structure Search (α : Type) where
  all : List α
  has : α → Bool
  honest : ∀ n, has n = true → n ∈ all

/-- whether nothing is missing among what was found: the start is there, and all that is used by anything there. -/
def closed {α : Type} (uses : α → List α) (start : α) (found : Search α) : Bool :=
  found.has start && found.all.all fun n => (uses n).all found.has

/-- if nothing is missing, everything that the start leads to was found. -/
theorem closed_misses_nothing {α : Type} {uses : α → List α} {start m : α} {found : Search α} (h : closed uses start found = true)
    (l : Leads uses start m) : m ∈ found.all := by
  simp only [closed, Bool.and_eq_true, List.all_eq_true] at h
  have s := found.honest _ h.1
  replace h := h.2
  induction l with
  | self _ => exact s
  | step hm _ ih => exact ih (found.honest _ (h _ s _ hm))

/-- the certificate of a proof, if what was found misses nothing. -/
def certify {α : Type} (r : Reading α) (start : α) (found : Search α) : Option Certificate :=
  if closed r.uses start found = true then
    some { axioms := (found.all.filter r.isAxiom).map r.name, records := (found.all.filter r.isRecord).map r.name, definitions := [] }
  else none

/-- every axiom and every record behind a proof stands on its certificate, however many steps away it is. -/
theorem certify_is_complete {α : Type} {r : Reading α} {start m : α} {found : Search α} {k : Certificate} (h : certify r start found = some k)
    (l : Leads r.uses start m) : (r.isAxiom m = true → r.name m ∈ k.axioms) ∧ (r.isRecord m = true → r.name m ∈ k.records) := by
  unfold certify at h
  split at h
  · next c =>
    have hm := closed_misses_nothing c l
    cases h
    exact ⟨fun a => List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, a⟩, rfl⟩, fun a => List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨hm, a⟩, rfl⟩⟩
  · cases h

/-! ## The decision -/

/-- what is known about an answer at the end, besides what its proof rests on. -/
structure Question where
  /-- the challenge's fingerprint now. -/
  asked : String
  /-- the certification of the challenge, if there is one. -/
  certified : Option Certification
  /-- whether Lean's kernel accepts a proof of exactly that challenge. -/
  exact : Bool
  /-- the records that count as wrong. -/
  wrong : List String
  /-- whose records and which sources the challenge allows. -/
  limits : Limits
  /-- the AIs that are said to have helped with the answer. -/
  ais : List String
  /-- what is known of each record behind it. -/
  origins : List Origin

/-- the records on a certificate about which nothing was handed over. -/
def Question.unknown (q : Question) (k : Certificate) : List String := k.records.filter fun r => !q.origins.any (·.record == r)

/-- why an answer with this certificate isn't accepted, if it isn't. -/
def Question.refusal (q : Question) (k : Certificate) : Option String :=
  Answer.refusal leansAxioms
    { asked := q.asked, certified := q.certified, exact := q.exact, certificate := k, wrong := q.wrong,
      outside := (q.unknown k).map ("nothing is known about " ++ ·) ++ q.limits.refusals q.ais q.origins }

/-- why an answer isn't accepted, if it isn't: the whole decision, from what was read and what is known. -/
def decided {α : Type} (r : Reading α) (start : α) (found : Search α) (q : Question) : Option String :=
  match certify r start found with
  | none => some "what its proof rests on could not be listed in full"
  | some k => q.refusal k

/-- **what the tool accepts follows the rules**: the challenge is certified as it is now, Lean accepts a proof of exactly that, and whatever
    the proof leads to, an axiom is one of Lean's three, and a record is on the certificate, isn't marked as wrong, and was entered by
    somebody and fetched from somewhere that the challenge allows. -/
theorem accepted_follows_the_rules {α : Type} {r : Reading α} {start : α} {found : Search α} {q : Question} (h : decided r start found q = none) :
    (∃ c, q.certified = some c ∧ c.fingerprint = q.asked) ∧ q.exact = true ∧
    ∃ k, certify r start found = some k ∧ ∀ m, Leads r.uses start m →
      (r.isAxiom m = true → r.name m ∈ leansAxioms) ∧
      (r.isRecord m = true → r.name m ∈ k.records ∧ r.name m ∉ q.wrong ∧
        ∃ o ∈ q.origins, o.record = r.name m ∧ (∀ ps, q.limits.people = some ps → ∃ w ∈ ps, o.who = some w) ∧
          (∀ ss, q.limits.sources = some ss → ∃ s ∈ ss, o.source = some s)) := by
  unfold decided at h
  split at h
  · cases h
  next k hk =>
  obtain ⟨c, e, a, w, o⟩ := (Standard.accepted_means _ _).mp h
  obtain ⟨u, l⟩ := List.append_eq_nil_iff.mp o
  refine ⟨c, e, k, hk, fun m hm => ?_⟩
  obtain ⟨ha, hr⟩ := certify_is_complete hk hm
  refine ⟨fun x => a _ (ha x), fun x => ⟨hr x, w _ (hr x), ?_⟩⟩
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp u) _ (hr x)
  simp only [Bool.not_eq_true, Bool.not_eq_false', List.any_eq_true, beq_iff_eq] at this
  obtain ⟨g, hg, n⟩ := this
  exact ⟨g, hg, n, accepted_means l g hg⟩

/-- if the challenge asks for work without an AI, none is named for the answer or for any record it was asked about. -/
theorem accepted_names_no_ai {α : Type} {r : Reading α} {start : α} {found : Search α} {q : Question} (h : decided r start found q = none)
    (n : q.limits.noAI = true) : q.ais = [] ∧ ∀ o ∈ q.origins, o.ais = [] := by
  unfold decided at h
  split at h
  · cases h
  · exact accepted_without_ai (List.append_eq_nil_iff.mp ((Standard.accepted_means _ _).mp h).2.2.2.2).2 n

end Organum.Platform

/-- how this file came in. -/
def Organum.PlatformDecide_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-29", route := "manual", submitter := "Daesere" }
