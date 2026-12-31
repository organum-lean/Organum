import Organum.PlatformDecide

/-!
# Verdict

What a program may say about a result at the end. There are two things to say. *Proved*: Lean accepts a proof of exactly this statement, and no record behind
it is marked as wrong by whoever entered it. *Accepted*: it is proved, and it is the answer to a challenge that somebody certified. The first needs nobody
to say what the statement is for. The second does, and it names who said so.

Whoever certified a challenge can say later that this was wrong. Then the answer is no longer accepted, and it stays proved. What anybody else says
about it is an objection, which readers see and which ends nothing.

Taken on trust are the facts that a program hands over, as `PlatformDecide.lean` lists them, and also that a certification, a mark or a comparison is by whom it names.
-/

namespace Organum.Platform

open Standard

/-- what stands where a detail is not known. It is written down, so that nobody takes it for forgotten. -/
def unknownDetail : String := "unknown"

/-- the details of a program's run that are not known, each in words. -/
def unknownsOf (r : Run) : List String :=
  ([("its command", [r.command]), ("the language or program that ran it", [r.language]), ("that one's version", [r.version]),
    ("the files of the program", r.code.map (·.file)), ("the fingerprints of the program's files", r.code.map (·.fingerprint)),
    ("the files it read", r.inputs.map (·.file)), ("the fingerprints of the files it read", r.inputs.map (·.fingerprint)),
    ("the fingerprint of what it gave", [r.output]), ("who ran it", [r.who]), ("the day", [r.day])].filter (·.2.contains unknownDetail)).map (·.1)

/-- a certification as it is kept: with a name of its own, so that a mark can speak of it, and whether an AI gave it. -/
structure Certified where
  id : String
  says : Certification
  ai : Bool
  /-- whether whoever gave it signed it, or it stands in what they themselves made. Otherwise it is only somebody's word that they gave it. -/
  signed : Bool
  deriving Repr, DecidableEq

/-- whether whoever gave a certification marked it as wrong. A mark is a `Retraction` whose `record` is the certification's own name. -/
def takenBack (marks : List Retraction) (c : Certified) : Bool := marks.any fun m => m.record == c.id && m.who == c.says.who

/-- the certifications of what has this fingerprint that still stand. A challenge can have several: a person can certify it, and an AI too. -/
def standingFor (asked : String) (marks : List Retraction) (cs : List Certified) : List Certified :=
  cs.filter fun c => c.signed && c.says.fingerprint == asked && !takenBack marks c

/-- that somebody compared a record with its source. -/
structure Comparison where
  record : String
  who : String
  /-- what it was compared with. -/
  source : String
  day : String
  deriving Repr, DecidableEq

/-- if a challenge asks that one of these people compared each record with its source, why these records don't fit. -/
def uncompared (people : Option (List String)) (done : List Comparison) (records : List String) : List String :=
  match people with
  | none => []
  | some ps => (records.filter fun r => !done.any fun c => c.record == r && ps.contains c.who).map fun r =>
      "it rests on " ++ r ++ ", and none of those whom the challenge names compared that with its source"

/-- what is known about a result at the end, besides what its proof rests on. -/
structure Known where
  /-- the fingerprint now of the challenge that it states; empty if it states none. -/
  asked : String
  /-- whether Lean's kernel accepts a proof of exactly what is shown. -/
  exact : Bool
  /-- whether what is shown is exactly that challenge, with nothing in front of it. -/
  answers : Bool
  /-- the records that count as wrong. -/
  wrong : List String
  /-- every certification of that challenge, and every mark on one. -/
  certified : List Certified
  marks : List Retraction
  /-- whose records and which sources the challenge allows. -/
  limits : Limits
  /-- who must have compared each record with its source, if the challenge says so. -/
  comparedBy : Option (List String)
  comparisons : List Comparison
  /-- the version of Lean that checked it, and the versions that are known to be faulty. -/
  lean : String
  faulty : List String
  /-- the AIs that are said to have helped with it. -/
  ais : List String
  /-- what is known of each record behind it. -/
  origins : List Origin

/-- what is asked of `decided` with this certification and these limits. -/
def Known.question (k : Known) (c : Option Certification) (l : Limits) : Question :=
  { asked := k.asked, certified := c, exact := k.exact, wrong := k.wrong, limits := l, ais := k.ais, origins := k.origins }

/-- why a result is not proved from its records, if it isn't: the same decision as for an answer, without asking who certified what. -/
def unproved {α : Type} (r : Reading α) (start : α) (found : Search α) (k : Known) : Option String :=
  if k.lean ∈ k.faulty then some "it was checked with a version of Lean that is known to be faulty"
  else decided r start found (k.question (some { challenge := "", fingerprint := k.asked, who := "", day := "" }) { people := none, sources := none, noAI := false })

/-- what a program says about a result. -/
inductive Outcome
  /-- it isn't proved from its records, and why. -/
  | refused (why : String)
  /-- it is proved from its records, and why it isn't accepted. -/
  | proved (why : String)
  /-- it is proved, and it is the answer to a challenge that these certify. -/
  | accepted (certified : List Certified)
  deriving Repr, DecidableEq

/-- why no certification stands. -/
def uncertified (k : Known) : String :=
  if k.certified = [] then "nobody has certified the challenge"
  else if k.certified.all (!·.signed) = true then "whoever is said to have certified the challenge didn't sign that"
  else if k.certified.all (fun c => !c.signed || c.says.fingerprint != k.asked) = true then "the challenge changed since it was certified"
  else "whoever certified the challenge marked that as wrong"

/-- what is said of a result: the whole decision. -/
def outcome {α : Type} (r : Reading α) (start : α) (found : Search α) (k : Known) : Outcome :=
  match unproved r start found k with
  | some why => .refused why
  | none =>
    match standingFor k.asked k.marks k.certified with
    | [] => .proved (uncertified k)
    | c :: cs =>
      if k.answers = false then .proved "it states something else than the challenge asks" else
      match decided r start found (k.question (some c.says) k.limits), uncompared k.comparedBy k.comparisons (k.origins.map (·.record)) with
      | some why, _ => .proved why
      | none, w :: ws => .proved ("the challenge doesn't allow it: " ++ "; ".intercalate (w :: ws))
      | none, [] => .accepted (c :: cs)

/-- whether it is at least proved. -/
def Outcome.isProved : Outcome → Bool
  | .refused _ => false
  | _ => true

/-! ## What the two words mean -/

/-- **proved from its records**: the version of Lean isn't known to be faulty, Lean accepts a proof of exactly what is shown, and of whatever the proof leads
    to, an axiom is one of Lean's three, and a record is on the certificate and isn't marked as wrong. A record leads to what it was made from. -/
theorem proved_means {α : Type} {r : Reading α} {start : α} {found : Search α} {k : Known} (h : (outcome r start found k).isProved = true) :
    k.lean ∉ k.faulty ∧ k.exact = true ∧ ∃ c, certify r start found = some c ∧ ∀ m, Leads r.uses start m →
      (r.isAxiom m = true → r.name m ∈ leansAxioms) ∧ (r.isRecord m = true → r.name m ∈ c.records ∧ r.name m ∉ k.wrong ∧ ∃ o ∈ k.origins, o.record = r.name m) := by
  have u : unproved r start found k = none := by
    unfold outcome at h
    split at h
    · cases h
    · assumption
  unfold unproved at u
  split at u
  · cases u
  · next f =>
    obtain ⟨_, e, c, hc, l⟩ := accepted_follows_the_rules u
    refine ⟨f, e, c, hc, fun m hm => ⟨(l m hm).1, fun hr => ?_⟩⟩
    obtain ⟨a, w, o, ho, n, _⟩ := (l m hm).2 hr
    exact ⟨a, w, o, ho, n⟩

/-- if a challenge names who must compare the records with their source, nothing is wrong only if one of them did, for each record. -/
theorem uncompared_none {people : Option (List String)} {done : List Comparison} {records : List String} (h : uncompared people done records = []) :
    ∀ ps, people = some ps → ∀ r ∈ records, ∃ c ∈ done, c.record = r ∧ c.who ∈ ps := by
  rintro ps rfl r hr
  have := List.filter_eq_nil_iff.mp (List.map_eq_nil_iff.mp h) r hr
  simpa using this

/-- **accepted**: it states exactly the challenge; there is a certification; each of those named is of the challenge as it is now, signed by whoever gave it, and they didn't mark it as wrong; and every
    record behind the proof was entered by somebody, and fetched from somewhere, that the challenge allows, and compared as it asks. -/
theorem accepted_outcome_means {α : Type} {r : Reading α} {start : α} {found : Search α} {k : Known} {cs : List Certified} (h : outcome r start found k = .accepted cs) :
    k.answers = true ∧ cs ≠ [] ∧ (∀ c ∈ cs, c ∈ k.certified ∧ c.signed = true ∧ c.says.fingerprint = k.asked ∧ ∀ m ∈ k.marks, m.record = c.id → m.who ≠ c.says.who) ∧
    ∀ m, Leads r.uses start m → r.isRecord m = true → ∃ o ∈ k.origins, o.record = r.name m ∧
      (∀ ps, k.limits.people = some ps → ∃ w ∈ ps, o.who = some w) ∧ (∀ ss, k.limits.sources = some ss → ∃ s ∈ ss, o.source = some s) ∧
      (∀ ps, k.comparedBy = some ps → ∃ c ∈ k.comparisons, c.record = r.name m ∧ c.who ∈ ps) := by
  unfold outcome at h
  repeat' split at h
  all_goals cases h
  next c cs' hs ha _ _ hd hu =>
  refine ⟨by simpa using ha, by simp, fun x hx => ?_, fun m hm hr => ?_⟩
  · rw [← hs] at hx
    obtain ⟨a, b⟩ := List.mem_filter.mp hx
    simp only [takenBack, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true', List.any_eq_false, not_and] at b
    exact ⟨a, b.1.1, b.1.2, fun n hn e => b.2 n hn e⟩
  · obtain ⟨_, _, _, _, l⟩ := accepted_follows_the_rules hd
    obtain ⟨_, _, o, ho, n, p, s⟩ := (l m hm).2 hr
    exact ⟨o, ho, n, p, s, fun ps hp => uncompared_none hu ps hp _ (List.mem_map.mpr ⟨o, ho, n⟩)⟩

/-! ## What marks on a certification do -/

/-- marks on certifications never change whether something is proved. -/
theorem marks_keep_proved {α : Type} (r : Reading α) (start : α) (found : Search α) (k : Known) (marks : List Retraction) :
    (outcome r start found { k with marks := marks }).isProved = (outcome r start found k).isProved := by
  have e : unproved r start found { k with marks := marks } = unproved r start found k := rfl
  have p : ∀ k' : Known, (outcome r start found k').isProved = (unproved r start found k').isNone := by
    intro k'
    unfold outcome
    repeat' split
    all_goals simp_all [Outcome.isProved]
  rw [p, p, e]

/-- a mark by somebody who gave none of the certifications changes nothing. -/
theorem an_objection_ends_nothing {α : Type} (r : Reading α) (start : α) (found : Search α) (k : Known) (m : Retraction) (h : ∀ c ∈ k.certified, m.who ≠ c.says.who) :
    outcome r start found { k with marks := m :: k.marks } = outcome r start found k := by
  have e : standingFor k.asked (m :: k.marks) k.certified = standingFor k.asked k.marks k.certified := by
    refine List.filter_congr fun c hc => ?_
    simp [takenBack, beq_eq_false_iff_ne.mpr (h c hc)]
  have u : unproved r start found { k with marks := m :: k.marks } = unproved r start found k := rfl
  unfold outcome
  rw [u]
  simp only [e]
  rfl

/-- once everybody who certified a challenge marked that as wrong, no answer to it is accepted. -/
theorem taken_back_ends_it {α : Type} (r : Reading α) (start : α) (found : Search α) (k : Known) (h : ∀ c ∈ k.certified, ∃ m ∈ k.marks, m.record = c.id ∧ m.who = c.says.who)
    (cs : List Certified) : outcome r start found k ≠ .accepted cs := by
  intro a
  obtain ⟨_, n, l, _⟩ := accepted_outcome_means a
  obtain ⟨c, hc⟩ := List.exists_mem_of_ne_nil cs n
  obtain ⟨m, hm, i, w⟩ := h c (l c hc).1
  exact (l c hc).2.2.2 m hm i w

end Organum.Platform

/-- how this file came in. -/
def Organum.PlatformVerdict_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-31", route := "manual", submitter := "Daesere" }
