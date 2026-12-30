import Organum.Core

/-!
# Platform

The platform, as Lean: what a user can do, when it is allowed, and what it makes public.
A tool compiled from these definitions does what the theorems at the end say. Files, the
network, Git and the screen are outside them: the tool reports what happened there as actions.

Everything a user does is a step, kept in a log on their own machine. Publishing shows
the files checked, and only the steps the user picks; those become an observation, a `Record` like
any other. What was not picked stays private and is not mentioned.
-/

namespace Organum.Platform

/-- one thing a user does. A record is named by an id that holds the hash of its contents. -/
inductive Action where
  /-- enter data; `origin` says what it came from. -/
  | record (id origin : String)
  /-- say that a record is wrong. -/
  | retract (id reason : String)
  /-- check the project as its files stand (`files` is their hash): whether everything held,
      the records it uses, and each claim with the records it rests on. -/
  | check (files : String) (passed : Bool) (records : List String) (claims : List (String × List String))
  /-- publish the files checked and the records they use, with the steps of the log at the places
      in `shown`. -/
  | publish (files : String) (records : List String) (shown : List Nat)
  deriving Repr, DecidableEq

/-- an action, with who did it and when. -/
structure Step where
  who  : String
  time : String
  did  : Action
  deriving Repr, DecidableEq

/-- what has been done in a project, oldest first. -/
abbrev Log := List Step

/-! ## Reading a log -/

/-- the places a step makes public: the list given when publishing, nothing for any other action. -/
def shownBy (r : Step) : List Nat :=
  match r.did with
  | .publish _ _ shown => shown
  | _ => []

/-- the places of the log that are public. -/
def published (l : Log) : List Nat := l.flatMap shownBy

/-- the public steps, in order. -/
def publicSteps (l : Log) : List Step :=
  (List.range l.length).filterMap fun i => if (published l).contains i then l[i]? else none

/-- the public steps as an observation. -/
def observation (l : Log) (i : Intake) : Record (List Step) := ⟨publicSteps l, i⟩

/-- the records published so far. -/
def publishedRecords (l : Log) : List String :=
  l.flatMap fun r =>
    match r.did with
    | .publish _ records _ => records
    | _ => []

/-- the record a step enters. -/
def entersId (r : Step) : Option String :=
  match r.did with
  | .record id _ => some id
  | _ => none

/-- the record a step retracts. -/
def retractsId (r : Step) : Option String :=
  match r.did with
  | .retract id _ => some id
  | _ => none

/-- the ids of the records entered. -/
def entered (l : Log) : List String := l.filterMap entersId

/-- the ids of the records retracted. -/
def retracted (l : Log) : List String := l.filterMap retractsId

/-- the last check: files, whether it passed, records, claims. -/
def lastCheck (l : Log) : Option (String × Bool × List String × List (String × List String)) :=
  l.reverse.findSome? fun r =>
    match r.did with
    | .check f p rs cs => some (f, p, rs, cs)
    | _ => none

/-- the claims that held at the last check that passed, each with the records it rests on. -/
def standing (l : Log) : List (String × List String) :=
  (l.reverse.findSome? fun r =>
    match r.did with
    | .check _ true _ cs => some cs
    | _ => none).getD []

/-- each standing claim that rests on a retracted record, with that record. -/
def flagged (l : Log) : List (String × String) :=
  (standing l).flatMap fun c => (c.2.filter (retracted l).contains).map fun id => (c.1, id)

/-- whether record `id` was retracted at a place in `places`. -/
def retractionIn (l : Log) (places : List Nat) (id : String) : Bool :=
  places.any fun i => (l[i]?.bind retractsId) == some id

/-! ## What is allowed -/

/-- why publishing may not go ahead, if it may not: what is published must be what was checked, and data
    the user knows to be wrong cannot go out as if it were right. -/
def publishRefusal (l : Log) (files : String) (records : List String) (shown : List Nat) : Option String :=
  match lastCheck l with
  | none => some "nothing has been checked yet"
  | some (checked, passed, used, _) =>
    if passed = false then some "the last check did not pass"
    else if checked ≠ files then some "the files changed since the last check"
    else if records ≠ used then some "the records are not the ones checked"
    else if shown.any (fun i => decide (l.length ≤ i)) = true then some "only steps that exist can be shown"
    else if (retracted l).all (fun id => !(publishedRecords l ++ records).contains id ||
        retractionIn l (published l ++ shown) id) = false then
      some "a published record was retracted, and a reader would not be told"
    else none

/-- why an action is not allowed, if it is not. -/
def refusal (l : Log) : Action → Option String
  | .record id _ => if (entered l).contains id then some "already recorded" else none
  | .retract id _ =>
    if (entered l).contains id = false then some "no such record"
    else if (retracted l).contains id then some "already retracted" else none
  | .check _ _ records _ =>
    if records.all (entered l).contains = false then some "it uses data that was not recorded" else none
  | .publish files records shown => publishRefusal l files records shown

/-- do one thing: it is added to the log, or refused with the reason. -/
def step (l : Log) (r : Step) : Except String Log :=
  match refusal l r.did with
  | none => .ok (l ++ [r])
  | some why => .error why

/-- run a saved log from the start, so that a log no user could have made is refused. -/
def replay (rs : List (Step)) : Except String Log := rs.foldlM step []

/-! ## What it promises -/

/-- an action that is allowed adds one step and changes no earlier one. -/
theorem step_appends {l l' : Log} {r : Step} (h : step l r = .ok l') : l' = l ++ [r] := by
  unfold step at h
  split at h
  · injection h with h; exact h.symm
  · cases h

/-- nothing is lost or changed: every step stays at its place. -/
theorem step_keeps {l l' : Log} {r : Step} (h : step l r = .ok l') {i : Nat}
    (hi : i < l.length) : l'[i]? = l[i]? := by
  rw [step_appends h, List.getElem?_append_left hi]

/-- nothing is published by any other action. -/
theorem only_publishing_publishes {l l' : Log} {r : Step} (h : step l r = .ok l')
    (hr : ∀ f rs s, r.did ≠ .publish f rs s) : published l' = published l := by
  rw [step_appends h]
  have : shownBy r = [] := by
    unfold shownBy; split
    · next f rs s e => exact absurd e (hr f rs s)
    · rfl
  simp [published, this]

/-- publishing shows the picked steps and no other. -/
theorem publish_shows_picked {l l' : Log} {r : Step} {f : String} {rs : List String} {s : List Nat}
    (h : step l r = .ok l') (hr : r.did = .publish f rs s) : published l' = published l ++ s := by
  rw [step_appends h]
  simp [published, shownBy, hr]

/-- what is public stays public. -/
theorem published_stays {l l' : Log} {r : Step} (h : step l r = .ok l') {i : Nat}
    (hi : i ∈ published l) : i ∈ published l' := by
  rw [step_appends h]
  simp only [published, List.flatMap_append, List.mem_append]
  exact .inl hi

/-- what holds when publishing is allowed. -/
theorem publish_allowed {l : Log} {f : String} {rs : List String} {s : List Nat}
    (h : publishRefusal l f rs s = none) :
    (∃ cs, lastCheck l = some (f, true, rs, cs)) ∧
      ∀ id ∈ retracted l, id ∈ publishedRecords l ++ rs → retractionIn l (published l ++ s) id = true := by
  unfold publishRefusal at h
  split at h
  · cases h
  · next checked passed used claims e =>
    repeat' split at h
    all_goals first | cases h | skip
    next h1 h2 h3 _ h5 =>
    simp only [Bool.not_eq_false, Decidable.not_not] at h1 h2 h3 h5
    refine ⟨⟨claims, by rw [e, h1, h2, h3]⟩, ?_⟩
    intro id hid hin
    have := List.all_eq_true.mp h5 id hid
    rcases (Bool.or_eq_true _ _).mp this with hn | hy
    · rw [List.contains_iff_mem.mpr hin] at hn; cases hn
    · exact hy

/-- what is published is exactly what was last checked, and it passed. -/
theorem publish_was_checked {l l' : Log} {r : Step} {f : String} {rs : List String} {s : List Nat}
    (h : step l r = .ok l') (hr : r.did = .publish f rs s) : ∃ cs, lastCheck l = some (f, true, rs, cs) := by
  unfold step at h
  split at h
  · next e => rw [hr] at e; exact (publish_allowed e).1
  · cases h

/-- a step is in the published observation only if its author picked it, and it is there unchanged. -/
theorem observation_true {l : Log} {k : Intake} {s : Step} (h : s ∈ (observation l k).value) :
    ∃ i ∈ published l, l[i]? = some s := by
  simp only [observation, publicSteps, List.mem_filterMap] at h
  obtain ⟨j, _, hj⟩ := h
  split at hj
  · next hp => exact ⟨j, by simpa using hp, hj⟩
  · cases hj

/-- no record is published as right when the user has said it is wrong: after publishing, every published
    record that had been retracted has its retraction public too. -/
theorem publish_shows_retractions {l l' : Log} {r : Step} {f : String} {rs : List String} {s : List Nat}
    (h : step l r = .ok l') (hr : r.did = .publish f rs s) {id : String} (hid : id ∈ retracted l)
    (hin : id ∈ publishedRecords l') : retractionIn l (published l') id = true := by
  rw [publish_shows_picked h hr]
  have hp : publishedRecords l' = publishedRecords l ++ rs := by
    rw [step_appends h]; simp [publishedRecords, hr]
  rw [hp] at hin
  unfold step at h
  split at h
  · next e => rw [hr] at e; exact (publish_allowed e).2 id hid hin
  · cases h

/-- a retraction is never undone by a later step. -/
theorem retracted_stays {l l' : Log} {r : Step} (h : step l r = .ok l') {id : String}
    (hid : id ∈ retracted l) : id ∈ retracted l' := by
  rw [step_appends h]
  simp only [retracted, List.filterMap_append, List.mem_append]
  exact .inl hid

/-- a retraction reaches every standing claim that rests on the record. -/
theorem retraction_reaches {l : Log} {id claim : String} {on : List String} (hid : id ∈ retracted l)
    (hcl : (claim, on) ∈ standing l) (hon : id ∈ on) : (claim, id) ∈ flagged l := by
  unfold flagged
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, List.contains_iff_mem]
  exact ⟨(claim, on), hcl, id, ⟨hon, hid⟩, rfl⟩

/-- retracting a record leaves every standing claim standing, so none drops out unmarked. -/
theorem retract_keeps_standing {l l' : Log} {r : Step} {id why : String} (h : step l r = .ok l')
    (hr : r.did = .retract id why) : standing l' = standing l := by
  rw [step_appends h]
  simp [standing, hr]

/-- running a log gives back that log: replaying changes nothing. -/
theorem replay_same {rs : List (Step)} {l : Log} (h : replay rs = .ok l) : l = rs := by
  have key : ∀ (rs : List (Step)) (a l : Log), rs.foldlM step a = Except.ok l → l = a ++ rs := by
    intro rs
    induction rs with
    | nil => intro a l h; simp only [List.foldlM_nil] at h; injection h with h; simp [h]
    | cons r rs ih =>
      intro a l h
      rw [List.foldlM_cons] at h
      cases hs : step a r with
      | error e => rw [hs] at h; cases h
      | ok b =>
        rw [hs] at h
        rw [ih b l h, step_appends hs, List.append_assoc]; rfl
  simpa using key rs [] l h

end Organum.Platform

/-- how this file came in. -/
def Organum.Platform_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-26", route := "manual", submitter := "Daesere" }
