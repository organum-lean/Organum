import Organum.Core

/-!
# Standard

The rules that hold for every program that works with Organum entries, wherever they are kept: when an answer is accepted, what is
said of it, what a mark that a record is wrong does, and which key stands for whom. Nothing here knows of a tool, a website or an
account. The programs bring the facts; the theorems say what an answer means.

Taken on trust, since Lean can't see it: that the proof checker and the programs report what they found, and that a signature was
checked. What follows for a program is only as good as those facts.
-/

namespace Organum.Standard

/-! ## Records -/

/-- the ways in that have a name, before a colon and any details. A program shows any other way as it is written, and refuses nothing for it. -/
def ways : List String := ["manual", "fetch", "formaliser", "run", "program", "instrument", "person", "paper", "other"]

/-- the way in that a route names. -/
def way (route : String) : String := String.ofList (route.toList.takeWhile (· ≠ ':'))

/-- whether an entry leaves nothing blank about how it came in. What isn't known is written as unknown. -/
def complete (i : Intake) : Bool := [i.source, i.entered, i.route, i.submitter].all (!·.isEmpty)

/-- whether a record is what a program gave. -/
def ran (i : Intake) : Bool := way i.route = "run" || way i.route = "program"

/-- a file that a run used, with its fingerprint. -/
structure Input where
  file : String
  fingerprint : String
  deriving Repr, DecidableEq

/-- the details of a program's run. -/
structure Run where
  /-- the whole command, which is also how to repeat it. -/
  command : String
  /-- the language or program that ran it, and its version. -/
  language : String
  version : String
  /-- the files of the program itself. -/
  code : List Input
  /-- the files it read. -/
  inputs : List Input
  /-- the fingerprint of what it gave. -/
  output : String
  who : String
  day : String
  deriving Repr, DecidableEq

/-- why a run may not be entered, if it may not. -/
def Run.refusal (r : Run) : Option String :=
  if r.command.isEmpty = true then some "the run doesn't say which command it was"
  else if (r.language.isEmpty || r.version.isEmpty) = true then some "the run doesn't say which language it used and in which version"
  else if r.code = [] then some "the run doesn't name the file of its program"
  else if ((r.code ++ r.inputs).any fun i => i.file.isEmpty || i.fingerprint.isEmpty) = true then some "a file of the run has no fingerprint"
  else if r.output.isEmpty = true then some "the run doesn't say what it gave"
  else if (r.who.isEmpty || r.day.isEmpty) = true then some "the run doesn't say who ran it and when"
  else none

/-- a run that is entered leaves nothing out. -/
theorem run_means {r : Run} (h : r.refusal = none) : r.command.isEmpty = false ∧ r.language.isEmpty = false ∧ r.version.isEmpty = false ∧
    r.code ≠ [] ∧ (∀ i ∈ r.code ++ r.inputs, i.file.isEmpty = false ∧ i.fingerprint.isEmpty = false) ∧
    r.output.isEmpty = false ∧ r.who.isEmpty = false ∧ r.day.isEmpty = false := by
  unfold Run.refusal at h
  repeat' split at h
  all_goals first | cases h | skip
  simp_all
  rintro i (hi | hi)
  all_goals simp_all

/-! ## Answers -/

/-- the assumptions that a proof may use when Lean is the proof checker. -/
def leansAxioms : List String := ["propext", "Classical.choice", "Quot.sound"]

/-- whether what is certified rests on no assumption but these. -/
def assumesOnly (allowed : List String) (k : Certificate) : Bool := k.axioms.all allowed.contains

/-- what was found about an answer to a challenge. -/
structure Answer where
  /-- the challenge's fingerprint now, read apart from the answer. -/
  asked : String
  /-- the certification of the challenge, if there is one. -/
  certified : Option Certification
  /-- whether the proof checker accepts a proof of exactly that challenge, without any extra condition. -/
  exact : Bool
  /-- what the proof rests on. -/
  certificate : Certificate
  /-- the records marked as wrong by whoever entered them. -/
  wrong : List String
  /-- why the answer is outside the challenge's limits; empty if it isn't. -/
  outside : List String

/-- why an answer is not accepted, if it is not, when a proof may use these assumptions. -/
def Answer.refusal (allowed : List String) (a : Answer) : Option String :=
  match a.certified with
  | none => some "nobody has certified the challenge"
  | some c =>
    if c.fingerprint ≠ a.asked then some "the challenge changed since it was certified"
    else if a.exact = false then some "it is not proved exactly as the challenge asks"
    else if assumesOnly allowed a.certificate = false then some "its proof assumes something that is not proved"
    else if ∃ r ∈ a.certificate.records, r ∈ a.wrong then some "it rests on a record that is marked as wrong"
    else if a.outside ≠ [] then some ("the challenge doesn't allow it: " ++ "; ".intercalate a.outside)
    else none

/-- an answer is accepted exactly when the challenge is certified as it is now, the proof checker accepts a proof of exactly that,
    the proof assumes nothing that isn't allowed, no record behind it is marked as wrong, and it is within the limits. -/
theorem accepted_means (allowed : List String) (a : Answer) : a.refusal allowed = none ↔
    (∃ c, a.certified = some c ∧ c.fingerprint = a.asked) ∧ a.exact = true ∧ (∀ x ∈ a.certificate.axioms, x ∈ allowed) ∧
    (∀ r ∈ a.certificate.records, r ∉ a.wrong) ∧ a.outside = [] := by
  unfold Answer.refusal assumesOnly
  constructor
  · intro h; repeat' split at h
    all_goals simp_all
  · rintro ⟨⟨c, e, f⟩, b, d, g, o⟩
    have g' : ¬ ∃ r ∈ a.certificate.records, r ∈ a.wrong := fun ⟨r, h, w⟩ => g r h w
    have d' : a.certificate.axioms.all allowed.contains = true := List.all_eq_true.mpr fun x h => List.contains_iff_mem.mpr (d x h)
    rw [e]; simp only [f, b, d', ite_eq_right g', o]; simp

/-! ## Corrections -/

/-- a mark on a record, with the tag of who entered the record. -/
structure Mark where
  owner : String
  retraction : Retraction

/-- why a mark can't be read as one, if it can't. One without a reason or a day still counts, and readers see that these are not known. -/
def refusalToMark (r : Retraction) : Option String :=
  if r.record.isEmpty = true then some "say which record is wrong"
  else if r.who.isEmpty = true then some "say who marks it as wrong"
  else if r.replacement = some r.record then some "a record can't replace itself"
  else none

/-- the records that count as wrong for everybody: those that whoever entered them marked. -/
def fallen (l : List Mark) : List String := (l.filter fun m => m.retraction.who == m.owner).map (·.retraction.record)

/-- the marks of anybody else. They are shown, and each reader decides. -/
def objections (l : List Mark) : List Retraction := (l.filter fun m => m.retraction.who != m.owner).map (·.retraction)

/-- no mark is lost: each one counts or is shown as an objection. -/
theorem mark_counts_or_shows {l : List Mark} {m : Mark} (h : m ∈ l) : m.retraction.record ∈ fallen l ∨ m.retraction ∈ objections l := by
  by_cases e : m.retraction.who = m.owner
  · exact .inl (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨h, by simp [e]⟩, rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨m, List.mem_filter.mpr ⟨h, by simp [e]⟩, rfl⟩)

/-- nobody but whoever entered a record can make it count as wrong. -/
theorem only_the_owner {l : List Mark} {r : String} (h : r ∈ fallen l) : ∃ m ∈ l, m.retraction.record = r ∧ m.retraction.who = m.owner := by
  obtain ⟨m, hm, e⟩ := List.mem_map.mp h
  obtain ⟨hl, hw⟩ := List.mem_filter.mp hm
  exact ⟨m, hl, e, by simpa using hw⟩

/-! ## Keys -/

/-- a public key that stands for a tag, from a moment on. Every key but the first was announced by the one before it or by the spare
    key named with that one. Times are written `2026-12-29T10:00:00Z`, so that their order is that of the texts. -/
structure Key where
  key : String
  /-- the key that may announce the next one if this one is lost. -/
  spare : String
  since : String
  /-- whether the spare key announced this one, and not the key before it. -/
  bySpare : Bool := false
  deriving Repr, DecidableEq

/-- whether work signed at `time` by the last of the keys `offered` fits the keys known for that tag: it has all of them and perhaps
    newer ones, or it was signed with an older key before the next one took over. -/
def fits (known offered : List Key) (time : String) : Bool :=
  !offered.isEmpty && (known.isPrefixOf offered || (offered.isPrefixOf known && time ≠ "" &&
    (match known[offered.length]? with
    | some later => decide (time < later.since)
    | none => true)))

/-- a newer key of the same maker is never taken for somebody else's. -/
theorem newer_fits (known more : List Key) (time : String) (h : known ++ more ≠ []) : fits known (known ++ more) time = true := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true]
  exact ⟨by simpa using h, .inl (List.isPrefixOf_iff_prefix.mpr ⟨more, rfl⟩)⟩

/-- an old key gives nothing new away: what it signed counts only from before the next key took over. -/
theorem old_key_ends {known offered : List Key} {time : String} {later : Key} (h : fits known offered time = true)
    (hn : known[offered.length]? = some later) : time < later.since := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, hn] at h
  rcases h.2 with p | p
  · have := (List.isPrefixOf_iff_prefix.mp p).length_le
    have := (List.getElem?_eq_some_iff.mp hn).1
    omega
  · exact p.2

/-- keys that don't continue those known, and aren't their beginning, are never accepted. -/
theorem others_refused {known offered : List Key} {time : String} (h : fits known offered time = true) : known <+: offered ∨ offered <+: known := by
  simp only [fits, Bool.and_eq_true, Bool.or_eq_true] at h
  exact h.2.imp List.isPrefixOf_iff_prefix.mp fun p => List.isPrefixOf_iff_prefix.mp p.1.1

/-- where two lists of one maker's keys part: the first keys that differ. Nothing if one list is the beginning of the other. -/
def rivals : List Key → List Key → Option (Key × Key)
  | a :: as, b :: bs => if a = b then rivals as bs else some (a, b)
  | _, _ => none

/-- whether the first list counts instead of the second: they part, and only the first goes on with a key that the spare announced. A thief who has
    the key of every day doesn't have the spare. -/
def beats (a b : List Key) : Bool :=
  match rivals a b with
  | some (x, y) => x.bySpare && !y.bySpare
  | none => false

/-- whether work signed at `time` by the last of the keys `offered` counts as this maker's, when these lists of their keys are known. A list that another one
    beats plays no part. If two lists part and neither beats the other, nothing after that counts on either. -/
def countsAs (known : List (List Key)) (offered : List Key) (time : String) : Bool :=
  !offered.isEmpty && !known.any (beats · offered) && (known.filter fun k => !beats offered k && !known.any (beats · k)).all (fits · offered time)

/-- one list is known, and it isn't beaten: then only what fits it counts. -/
theorem counts_fits {k offered : List Key} {time : String} (h : countsAs [k] offered time = true) (b : beats offered k = false) (s : beats k k = false) :
    fits k offered time = true := by
  simp only [countsAs, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at h
  exact h.2 k ⟨by simp, by simp [b, s]⟩

/-- a list never parts from itself. -/
theorem beats_self (k : List Key) : beats k k = false := by
  have : rivals k k = none := by induction k with | nil => rfl | cons a as ih => simp [rivals, ih]
  simp [beats, this]

/-- work on a list that the spare's list beats never counts. -/
theorem spare_beats {known : List (List Key)} {k offered : List Key} (time : String) (h : k ∈ known) (b : beats k offered = true) : countsAs known offered time = false := by
  have : known.any (beats · offered) = true := List.any_eq_true.mpr ⟨k, h, b⟩
  simp [countsAs, this]

/-- lists that part don't fit each other. -/
theorem rivals_unfit {a b : List Key} {x : Key × Key} (h : rivals a b = some x) : ¬ a <+: b ∧ ¬ b <+: a := by
  induction a generalizing b with
  | nil => simp [rivals] at h
  | cons c as ih =>
    cases b with
    | nil => simp [rivals] at h
    | cons d bs =>
      by_cases e : c = d
      · subst e
        simp only [rivals, ite_true] at h
        simpa [List.cons_prefix_cons] using ih h
      · simp [List.cons_prefix_cons, e, Ne.symm e]

/-- if two lists part and the spare doesn't decide it, what is signed after that counts on neither. -/
theorem tie_ends {known : List (List Key)} {k offered : List Key} {x : Key × Key} (time : String) (h : k ∈ known) (r : rivals k offered = some x)
    (b : beats offered k = false) (s : ∀ l ∈ known, beats l k = false) : countsAs known offered time = false := by
  cases c : countsAs known offered time with
  | false => rfl
  | true =>
    simp only [countsAs, Bool.and_eq_true, List.all_eq_true, List.mem_filter] at c
    have f := c.2 k ⟨h, by
      have : known.any (beats · k) = false := List.any_eq_false.mpr fun l hl => by simp [s l hl]
      simp [b, this]⟩
    have := rivals_unfit r
    rcases others_refused f with p | p
    · exact absurd p this.1
    · exact absurd p this.2

end Organum.Standard

/-- how this file came in. -/
def Organum.Standard_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-29", route := "manual", submitter := "Daesere" }
