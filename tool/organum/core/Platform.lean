import Organum.Core

/-!
# Platform

The platform, as Lean: what a user can do, when it is allowed, and what it makes public.
The program people use is compiled from these definitions, so the theorems at the end are
about what runs. Files, the network, Git and the screen are outside it: the thin layer
around this file reports what happened there as actions.

Everything a user does is a step, kept in a log on their own machine. A push names the steps
it makes public, and those become an observation: a `Record` like any other.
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
  /-- publish the files checked, with the steps of the log at the places in `shown`;
      `left` says how many steps stay private. -/
  | push (files : String) (shown : List Nat) (left : Nat)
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

/-- the places a step makes public: a push's own list, nothing for any other action. -/
def shownBy (r : Step) : List Nat :=
  match r.did with
  | .push _ shown _ => shown
  | _ => []

/-- the places of the log that are public. -/
def published (l : Log) : List Nat := l.flatMap shownBy

/-- the public steps, each with its place in the log. -/
def publicSteps (l : Log) : List (Nat × Step) :=
  (List.range l.length).filterMap fun i =>
    if (published l).contains i then (l[i]?).map fun s => (i, s) else none

/-- the public steps as an observation. -/
def observation (l : Log) (i : Intake) : Record (List (Nat × Step)) := ⟨publicSteps l, i⟩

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

/-- whether record `id` was entered at a place in `places`. -/
def entryIn (l : Log) (places : List Nat) (id : String) : Bool :=
  places.any fun i => (l[i]?.bind entersId) == some id

/-- whether record `id` was retracted at a place in `places`. -/
def retractionIn (l : Log) (places : List Nat) (id : String) : Bool :=
  places.any fun i => (l[i]?.bind retractsId) == some id

/-- how many steps of the log are not among `places`. -/
def hidden (l : Log) (places : List Nat) : Nat :=
  (List.range l.length).countP fun i => !places.contains i

/-! ## What is allowed -/

/-- why a push may not go ahead, if it may not. -/
def pushRefusal (l : Log) (files : String) (shown : List Nat) (left : Nat) : Option String :=
  match lastCheck l with
  | none => some "nothing has been checked yet"
  | some (checked, passed, records, _) =>
    if passed = false then some "the last check did not pass"
    else if checked ≠ files then some "the files changed since the last check"
    else if shown.contains l.length = false then some "a push is itself a public step"
    else if shown.any (fun i => decide (l.length < i)) = true then some "a push can only show steps that exist"
    else if records.all (entryIn l (published l ++ shown)) = false then
      some "a record it uses would be published without the step that entered it"
    else if (retracted l).all (fun id => !entryIn l (published l ++ shown) id ||
        retractionIn l (published l ++ shown) id) = false then
      some "a published record was retracted, and the retraction would stay hidden"
    else if left ≠ hidden l (published l ++ shown) then some "the number of steps left out is wrong"
    else none

/-- why an action is not allowed, if it is not. -/
def refusal (l : Log) : Action → Option String
  | .record id _ => if (entered l).contains id then some "already recorded" else none
  | .retract id _ =>
    if (entered l).contains id = false then some "no such record"
    else if (retracted l).contains id then some "already retracted" else none
  | .check _ _ records _ =>
    if records.all (entered l).contains = false then some "it uses data that was not recorded" else none
  | .push files shown left => pushRefusal l files shown left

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

/-- nothing is published without a push. -/
theorem only_push_publishes {l l' : Log} {r : Step} (h : step l r = .ok l')
    (hr : ∀ f s n, r.did ≠ .push f s n) : published l' = published l := by
  rw [step_appends h]
  have : shownBy r = [] := by
    unfold shownBy; split
    · next f s n e => exact absurd e (hr f s n)
    · rfl
  simp [published, this]

/-- a push publishes the steps it shows and no other. -/
theorem push_publishes_shown {l l' : Log} {r : Step} {f : String} {s : List Nat} {n : Nat}
    (h : step l r = .ok l') (hr : r.did = .push f s n) : published l' = published l ++ s := by
  rw [step_appends h]
  simp [published, shownBy, hr]

/-- what is public stays public. -/
theorem published_stays {l l' : Log} {r : Step} (h : step l r = .ok l') {i : Nat}
    (hi : i ∈ published l) : i ∈ published l' := by
  rw [step_appends h]
  simp only [published, List.flatMap_append, List.mem_append]
  exact .inl hi

/-- what an allowed push satisfies. -/
theorem push_allowed {l : Log} {f : String} {s : List Nat} {n : Nat} (h : pushRefusal l f s n = none) :
    ∃ rs cs, lastCheck l = some (f, true, rs, cs) ∧
      (∀ id ∈ rs, entryIn l (published l ++ s) id = true) ∧
      (∀ id ∈ retracted l, entryIn l (published l ++ s) id = true →
        retractionIn l (published l ++ s) id = true) ∧
      n = hidden l (published l ++ s) := by
  unfold pushRefusal at h
  split at h
  · cases h
  · next checked passed records claims e =>
    repeat' split at h
    all_goals first | cases h | skip
    next h1 h2 _ _ h5 h6 h7 =>
    simp only [Bool.not_eq_false, Decidable.not_not] at h1 h2 h5 h6 h7
    refine ⟨records, claims, by rw [e, h1, h2], List.all_eq_true.mp h5, ?_, h7⟩
    intro id hid hin
    have := List.all_eq_true.mp h6 id hid
    simpa [hin] using this

/-- what is pushed is exactly what was last checked, and it passed. -/
theorem push_was_checked {l l' : Log} {r : Step} {f : String} {s : List Nat} {n : Nat}
    (h : step l r = .ok l') (hr : r.did = .push f s n) :
    ∃ rs cs, lastCheck l = some (f, true, rs, cs) := by
  unfold step at h
  split at h
  · next e => rw [hr] at e; obtain ⟨rs, cs, hc, _⟩ := push_allowed e; exact ⟨rs, cs, hc⟩
  · cases h

/-- the published observation holds a step only if some push showed it, and holds it unchanged. -/
theorem observation_true {l : Log} {k : Intake} {i : Nat} {s : Step}
    (h : (i, s) ∈ (observation l k).value) : i ∈ published l ∧ l[i]? = some s := by
  simp only [observation, publicSteps, List.mem_filterMap] at h
  obtain ⟨j, _, hj⟩ := h
  split at hj
  · next hp =>
    cases hl : l[j]? with
    | none => simp [hl] at hj
    | some t =>
      simp only [hl, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      exact ⟨by simpa using hp, hl⟩
  · cases hj

/-- a push says truly how many steps it keeps private. -/
theorem push_counts_hidden {l l' : Log} {r : Step} {f : String} {s : List Nat} {n : Nat}
    (h : step l r = .ok l') (hr : r.did = .push f s n) : n = hidden l (published l') := by
  rw [push_publishes_shown h hr]
  unfold step at h
  split at h
  · next e => rw [hr] at e; obtain ⟨_, _, _, _, _, hn⟩ := push_allowed e; exact hn
  · cases h

/-- no published record hides its retraction: if a record's entry is public after a push and
    it was retracted before, the retraction is public too. -/
theorem push_shows_retractions {l l' : Log} {r : Step} {f : String} {s : List Nat} {n : Nat}
    (h : step l r = .ok l') (hr : r.did = .push f s n) {id : String} (hid : id ∈ retracted l)
    (hin : entryIn l (published l') id = true) : retractionIn l (published l') id = true := by
  rw [push_publishes_shown h hr] at hin ⊢
  unfold step at h
  split at h
  · next e => rw [hr] at e; obtain ⟨_, _, _, _, ht, _⟩ := push_allowed e; exact ht id hid hin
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
