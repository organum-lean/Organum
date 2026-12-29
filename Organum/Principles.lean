import Organum.Standard

/-!
# Principles

The five principles of the standard, stated for any place that keeps entries: a folder, a website, a repository.

1. Anything not proved in Lean is a record.
2. Everything is tagged.
3. Tags are unique, and lead to whoever made the entry.
4. Every result shows what it rests on.
5. Nothing changes or disappears silently.

`refusal` is the whole rule for taking something in, and `rules_are_the_principles` says that it asks for these five and nothing else.
The theorems after it say what holds of everything that was ever put together by the rules. `they_agree` at the end is an example in
which all of it happens at once, so the principles don't contradict each other.

Taken on trust, since Lean can't see it: that the kernel accepted what is entered as proved, that a signature was checked, that a
fingerprint is of what it says it is, that a record is true, and that words mean what a reader takes them to mean.
-/

namespace Organum.Standard

/-- what an entry is. A certification and a mark are records too: they are somebody's word. -/
inductive What where
  | definition
  | challenge
  /-- a statement with a proof, the assumptions of that proof, and the challenge of which it is exactly an answer, if it is one. -/
  | proof (axioms : List String) (answers : Option String)
  | record (intake : Intake)
  | certified (c : Certification)
  | wrong (r : Retraction)
  deriving DecidableEq

/-- one entry. -/
structure Entry where
  name : String
  fingerprint : String
  /-- the tag of who made it. -/
  maker : String
  /-- the tag whose key signed it. -/
  signer : String
  /-- the entries that it uses itself. What those use follows from them. -/
  on : List String
  what : What
  deriving DecidableEq

/-- what an entry speaks of without resting on it. -/
def Entry.about (e : Entry) : List String :=
  match e.what with
  | .proof _ (some c) => [c]
  | .certified c => [c.challenge]
  | .wrong r => r.record :: r.replacement.toList
  | _ => []

/-- whether it says that something is so. A definition says what a word means, and a challenge asks. -/
def Entry.states (e : Entry) : Bool := match e.what with | .definition | .challenge => false | _ => true

/-- whether it is a record. -/
def Entry.isRecord (e : Entry) : Bool := match e.what with | .record _ | .certified _ | .wrong _ => true | _ => false

/-- whether Lean proved it from these assumptions alone. -/
def Entry.isProved (allowed : List String) (e : Entry) : Bool := match e.what with | .proof l _ => l.all allowed.contains | _ => false

/-- whether it is what a program gave. -/
def Entry.isRun (e : Entry) : Bool := match e.what with | .record i => ran i | _ => false

/-- whether it marks a record as wrong. -/
def Entry.isMark (e : Entry) : Bool := match e.what with | .wrong _ => true | _ => false

/-- whether what it says of its own maker and of how it came in is complete. -/
def Entry.signedInside (e : Entry) : Bool :=
  match e.what with
  | .record i => complete i && i.submitter == e.maker
  | .certified c => c.who == e.maker && !c.day.isEmpty && !c.fingerprint.isEmpty
  | .wrong r => r.who == e.maker
  | _ => true

/-- whether there is an entry with this name. -/
def has (es : List Entry) (n : String) : Bool := es.any (·.name == n)

/-! ## The principles, for one entry that comes to those already there -/

/-- 1. What it says is proved in Lean, or it is a record. -/
def provedOrRecord (allowed : List String) (e : Entry) : Bool := !e.states || e.isProved allowed || e.isRecord

/-- 2. It has a name, a fingerprint and a maker, and leaves nothing about them blank inside. -/
def tagged (e : Entry) : Bool := !e.name.isEmpty && !e.fingerprint.isEmpty && !e.maker.isEmpty && e.signedInside

/-- 3. Nothing else has its name, and its maker signed it. -/
def leadsToMaker (es : List Entry) (e : Entry) : Bool := !has es e.name && e.signer == e.maker

/-- 4. All that it uses or speaks of is there to be read. -/
def showsGround (es : List Entry) (e : Entry) : Bool := (e.on ++ e.about).all (has es)

/-- 5. A correction is an entry like any other, and says of which record, why and when. -/
def openlyCorrects (e : Entry) : Bool := match e.what with | .wrong r => (refusalToMark r).isNone | _ => true

/-- why an entry isn't taken in, if it isn't. -/
def refusal (allowed : List String) (es : List Entry) (e : Entry) : Option String :=
  if provedOrRecord allowed e = false then some "it isn't proved, so it can only come in as a record"
  else if tagged e = false then some "it doesn't say what it is, who made it or how it came in"
  else if leadsToMaker es e = false then some "its name is taken, or its maker didn't sign it"
  else if showsGround es e = false then some "it uses or names something that isn't here"
  else if openlyCorrects e = false then some "a mark must say which record is wrong, why, and when"
  else none

/-- the rule for taking something in asks for the five principles, and for nothing else. -/
theorem rules_are_the_principles (allowed : List String) (es : List Entry) (e : Entry) : refusal allowed es e = none ↔
    provedOrRecord allowed e = true ∧ tagged e = true ∧ leadsToMaker es e = true ∧ showsGround es e = true ∧ openlyCorrects e = true := by
  unfold refusal
  constructor
  · intro h; repeat' split at h
    all_goals simp_all
  · rintro ⟨a, b, c, d, f⟩; simp [a, b, c, d, f]

/-! ## What an entry rests on

The newest entry comes first in the list, and an entry uses only older ones. -/

/-- everything that an entry rests on, through any number of steps, and the entry itself. -/
def ground : List Entry → String → List String
  | [], _ => []
  | e :: es, n => if e.name = n then n :: e.on.flatMap (ground es) else ground es n

/-- whether all of that is still there. -/
def whole : List Entry → String → Bool
  | [], _ => false
  | e :: es, n => if e.name = n then e.on.all (whole es) else whole es n

/-- one entry rests on another: it is that one, or it uses something that rests on it. -/
inductive Rests (es : List Entry) : String → String → Prop
  | self {e : Entry} : e ∈ es → Rests es e.name e.name
  | step {e : Entry} {k m : String} : e ∈ es → k ∈ e.on → Rests es k m → Rests es e.name m

/-- the entry with this name. -/
def find (es : List Entry) (n : String) : Option Entry := es.find? (·.name == n)

/-- the marks, each with who made the record that it speaks of. -/
def marks : List Entry → List Mark
  | [] => []
  | e :: es => match e.what with
    | .wrong r => ⟨((find es r.record).map (·.maker)).getD "", r⟩ :: marks es
    | _ => marks es

/-- the certificate of an entry, worked out and never typed. -/
def certificate (es : List Entry) (e : Entry) : Certificate where
  axioms := match e.what with | .proof l _ => l | _ => []
  records := (ground es e.name).filter fun n => (find es n).any (·.isRecord)
  definitions := (ground es e.name).filter fun n => (find es n).any (·.what == .definition)

/-- whether an entry still stands: everything below it is there, and nothing below it is marked as wrong by its maker. -/
def stands (es : List Entry) (n : String) : Bool := whole es n && (ground es n).all fun m => !(fallen (marks es)).contains m

/-! ## Answers -/

/-- the newest certification of a challenge. -/
def certification (es : List Entry) (challenge : String) : Option Certification :=
  es.findSome? fun e => match e.what with | .certified c => if c.challenge = challenge then some c else none | _ => none

/-- what is found about an entry as an answer to this challenge. -/
def answerTo (es : List Entry) (e : Entry) (challenge : String) : Answer where
  asked := ((find es challenge).map (·.fingerprint)).getD ""
  certified := certification es challenge
  exact := match e.what with | .proof _ (some c) => c == challenge | _ => false
  certificate := certificate es e
  wrong := fallen (marks es)
  outside := []

/-- whether an entry is an accepted answer to a challenge without limits. -/
def accepted (allowed : List String) (es : List Entry) (e : Entry) (challenge : String) : Bool :=
  stands es e.name && ((answerTo es e challenge).refusal allowed).isNone

/-- what a reader is told that an entry is. -/
inductive Status where
  | proved
  /-- proved about what a program gave, which Lean didn't check. -/
  | fromRun
  | record
  | saysNothing
  | fallen
  | unproved
  deriving Repr, DecidableEq

/-- the status of an entry. -/
def status (allowed : List String) (es : List Entry) (e : Entry) : Status :=
  if stands es e.name = false then .fallen
  else if e.states = false then .saysNothing
  else if e.isRecord = true then .record
  else if e.isProved allowed = false then .unproved
  else if (ground es e.name).any fun n => (find es n).any (·.isRun) then .fromRun
  else .proved

/-! ## What is put together by the rules -/

/-- everything there, and a note for each thing that had to go. A note doesn't say what it was. -/
structure Book where
  entries : List Entry
  gone : List String

/-- take an entry in, or say why not. -/
def Book.add (allowed : List String) (b : Book) (e : Entry) : Except String Book :=
  match refusal allowed b.entries e with
  | some why => .error why
  | none => .ok { b with entries := e :: b.entries }

/-- erase an entry that may not stay, such as one about a person. A mark can't be erased, since what it says would be undone. Who may do
    this is for each place to say. -/
def Book.erase (b : Book) (n why : String) : Except String Book :=
  if (b.entries.any fun e => e.name == n && !e.isMark) = false then .error "there is no such entry, or it is a mark"
  else if why.isEmpty = true then .error "say why"
  else .ok { entries := b.entries.filter (·.name ≠ n), gone := why :: b.gone }

/-- what can come about by the rules. -/
inductive Made (allowed : List String) : Book → Prop
  | start : Made allowed ⟨[], []⟩
  | add {b b' : Book} {e : Entry} : Made allowed b → b.add allowed e = .ok b' → Made allowed b'
  | erase {b b' : Book} {n why : String} : Made allowed b → b.erase n why = .ok b' → Made allowed b'

/-- what is so when an entry was taken in. -/
theorem added {allowed : List String} {b b' : Book} {e : Entry} (h : b.add allowed e = .ok b') :
    refusal allowed b.entries e = none ∧ b' = { b with entries := e :: b.entries } := by
  unfold Book.add at h; split at h
  · cases h
  · next r => cases h; exact ⟨r, rfl⟩

/-- what is so when an entry was erased. -/
theorem erased {b b' : Book} {n why : String} (h : b.erase n why = .ok b') :
    (∃ e ∈ b.entries, e.name = n ∧ e.isMark = false) ∧ b' = ⟨b.entries.filter (·.name ≠ n), why :: b.gone⟩ := by
  unfold Book.erase at h; repeat' split at h
  all_goals first | cases h | skip
  next a _ => exact ⟨by simpa using a, rfl⟩

/-- a name is there when an entry has it. -/
theorem has_iff {es : List Entry} {n : String} : has es n = true ↔ ∃ e ∈ es, e.name = n := by simp [has]

/-- principles 1 to 3 hold of everything that was ever put together by the rules: each entry is proved or a record if it says anything,
    each is tagged and signed by its maker, and no two have the same name. -/
theorem always {allowed : List String} {b : Book} (h : Made allowed b) :
    (∀ e ∈ b.entries, provedOrRecord allowed e = true ∧ tagged e = true ∧ e.signer = e.maker) ∧
    b.entries.Pairwise (fun a c => a.name ≠ c.name) := by
  induction h with
  | start => simp
  | add _ h ih =>
    obtain ⟨r, rfl⟩ := added h
    obtain ⟨p, t, l, _, _⟩ := (rules_are_the_principles ..).mp r
    simp only [leadsToMaker, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at l
    refine ⟨fun e he => ?_, List.pairwise_cons.mpr ⟨fun c hc e => ?_, ih.2⟩⟩
    · rcases List.mem_cons.mp he with rfl | he
      · exact ⟨p, t, l.2⟩
      · exact ih.1 e he
    · have := has_iff.mpr ⟨c, hc, e.symm⟩; simp_all
  | erase _ h ih =>
    obtain ⟨_, rfl⟩ := erased h
    exact ⟨fun e he => ih.1 e (List.mem_filter.mp he).1, ih.2.filter _⟩

/-! ## Principle 4: every result shows what it rests on -/

/-- what something rests on is there. -/
theorem ground_there {es : List Entry} {n m : String} (h : m ∈ ground es n) : ∃ e ∈ es, e.name = m := by
  induction es generalizing n with
  | nil => simp [ground] at h
  | cons e es ih =>
    unfold ground at h; split at h
    · next hn =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨e, by simp, hn⟩
      · obtain ⟨k, _, hk⟩ := List.mem_flatMap.mp h
        obtain ⟨x, hx, e⟩ := ih hk; exact ⟨x, by simp [hx], e⟩
    · obtain ⟨x, hx, e⟩ := ih h; exact ⟨x, by simp [hx], e⟩

/-- what is whole is there. -/
theorem whole_there {es : List Entry} {n : String} (h : whole es n = true) : ∃ e ∈ es, e.name = n := by
  induction es with
  | nil => simp [whole] at h
  | cons e es ih =>
    unfold whole at h; split at h
    · next hn => exact ⟨e, by simp, hn⟩
    · obtain ⟨x, hx, e⟩ := ih h; exact ⟨x, by simp [hx], e⟩

/-- a new entry takes away nothing that others rest on. -/
theorem Rests.more {es : List Entry} {n m : String} (e : Entry) (h : Rests es n m) : Rests (e :: es) n m := by
  induction h with
  | self h => exact .self (by simp [h])
  | step h k _ ih => exact .step (by simp [h]) k ih

/-- the list of what an entry rests on leaves nothing out and adds nothing. -/
theorem ground_is_right {es : List Entry} (hd : es.Pairwise fun a c => a.name ≠ c.name) {n m : String} (h : whole es n = true) :
    m ∈ ground es n ↔ Rests es n m := by
  induction es generalizing n with
  | nil => simp [whole] at h
  | cons e es ih =>
    obtain ⟨he, hd'⟩ := List.pairwise_cons.mp hd
    -- what is whole among the older ones never comes back to the new one
    have old : ∀ {k m}, Rests (e :: es) k m → whole es k = true → Rests es k m := by
      intro k m r
      induction r with
      | @self x hx =>
        intro w
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨y, hy, q⟩ := whole_there w; exact absurd q.symm (he y hy)
        · exact .self hx
      | @step x k m hx hk _ ih' =>
        intro w
        rcases List.mem_cons.mp hx with rfl | hx
        · obtain ⟨y, hy, q⟩ := whole_there w; exact absurd q.symm (he y hy)
        · refine .step hx hk (ih' ?_)
          clear ih ih'
          have : ∀ {l : List Entry}, l.Pairwise (fun a c => a.name ≠ c.name) → x ∈ l → whole l x.name = true → ∀ k ∈ x.on, whole l k = true := by
            intro l
            induction l with
            | nil => intro _ h; cases h
            | cons y l il =>
              intro hp hm hw k hk
              obtain ⟨hy, hp'⟩ := List.pairwise_cons.mp hp
              have up : whole l k = true → whole (y :: l) k = true := by
                intro w; unfold whole; split
                · next q => obtain ⟨z, hz, q'⟩ := whole_there w; exact absurd (q.trans q'.symm) (hy z hz)
                · exact w
              unfold whole at hw
              rcases List.mem_cons.mp hm with rfl | hm
              · simp only [↓reduceIte] at hw; exact up (List.all_eq_true.mp hw k hk)
              · rw [ite_eq_right (hy x hm)] at hw; exact up (il hp' hm hw k hk)
          exact this hd' hx w _ hk
    unfold whole at h; unfold ground
    split at h
    · next hn =>
      subst hn
      rw [ite_eq_left rfl]
      have hw := List.all_eq_true.mp h
      constructor
      · intro hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact .self (by simp)
        · obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp hm
          exact .step (by simp) hk (((ih hd' (hw k hk)).mp hm).more e)
      · intro r
        generalize hq : e.name = q at r
        cases r with
        | self _ => simp
        | @step x k _ hx hk r =>
          have : x = e := by
            rcases List.mem_cons.mp hx with q | hx
            · exact q
            · exact absurd hq (he x hx)
          subst this
          exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨k, hk, (ih hd' (hw k hk)).mpr (old r (hw k hk))⟩)
    · next hn =>
      rw [ite_eq_right hn, ih hd' h]
      exact ⟨.more e, fun r => old r h⟩

/-- every record behind an entry stands on its certificate, however many steps away it is, and nothing else does. -/
theorem certificate_is_right {allowed : List String} {b : Book} (hb : Made allowed b) {e r : Entry} (hr : r ∈ b.entries)
    (h : whole b.entries e.name = true) : r.name ∈ (certificate b.entries e).records ↔ r.isRecord = true ∧ Rests b.entries e.name r.name := by
  have hd := (always hb).2
  have : find b.entries r.name = some r := by
    unfold find; generalize b.entries = es at hr hd
    induction es with
    | nil => cases hr
    | cons x es ih =>
      obtain ⟨hx, hd⟩ := List.pairwise_cons.mp hd
      rcases List.mem_cons.mp hr with rfl | hr
      · simp
      · rw [List.find?_cons_of_neg (by simpa using hx r hr)]; exact ih hr hd
  simp [certificate, List.mem_filter, ground_is_right hd h, this, and_comm]

/-! ## Principle 5: nothing changes or disappears silently -/

/-- a new entry changes nothing below the others. -/
theorem old_ground {es : List Entry} {e : Entry} {n : String} (h : e.name ≠ n) : ground (e :: es) n = ground es n ∧ whole (e :: es) n = whole es n := by
  simp [ground, whole, h]

/-- taking something in leaves everything else as it was, with all that it rests on. -/
theorem adding_changes_nothing {allowed : List String} {b b' : Book} {e : Entry} (h : b.add allowed e = .ok b') :
    b'.gone = b.gone ∧ (∀ x, x ∈ b'.entries ↔ x = e ∨ x ∈ b.entries) ∧
    ∀ n, has b.entries n = true → ground b'.entries n = ground b.entries n := by
  obtain ⟨r, rfl⟩ := added h
  refine ⟨rfl, fun x => List.mem_cons, fun n hn => (old_ground fun q => ?_).1⟩
  have := ((rules_are_the_principles ..).mp r).2.2.1
  simp_all [leadsToMaker]

/-- erasing takes away the one entry, and leaves a note. -/
theorem erasing_leaves_a_note {b b' : Book} {n why : String} (h : b.erase n why = .ok b') :
    b'.gone = why :: b.gone ∧ ∀ x, x ∈ b'.entries ↔ x ∈ b.entries ∧ x.name ≠ n := by
  obtain ⟨_, rfl⟩ := erased h
  exact ⟨rfl, fun x => by simp [List.mem_filter]⟩

/-- what rests on something erased no longer stands, and what doesn't keeps all that it rests on. -/
theorem erasing_reaches (es : List Entry) (r n : String) :
    (r ∈ ground es n → whole (es.filter (·.name ≠ r)) n = false) ∧
    (r ∉ ground es n → whole es n = true → whole (es.filter (·.name ≠ r)) n = true ∧ ground (es.filter (·.name ≠ r)) n = ground es n) := by
  induction es generalizing n with
  | nil => simp [ground, whole]
  | cons e es ih =>
    by_cases hr : e.name = r
    · have hf : (e :: es).filter (·.name ≠ r) = es.filter (·.name ≠ r) := by simp [hr]
      rw [hf]
      by_cases hn : e.name = n
      · have none : whole (es.filter (·.name ≠ r)) n = false := by
          cases q : whole (es.filter (·.name ≠ r)) n with
          | false => rfl
          | true => obtain ⟨x, hx, hx'⟩ := whole_there q; simp [List.mem_filter, hx', ← hn, hr] at hx
        exact ⟨fun _ => none, fun h => absurd (by simp [ground, ← hn, hr]) h⟩
      · simpa only [old_ground hn] using ih n
    · have hf : (e :: es).filter (·.name ≠ r) = e :: es.filter (·.name ≠ r) := by simp [hr]
      rw [hf]
      by_cases hn : e.name = n
      · subst hn
        simp only [ground, whole, ite_eq_left, List.mem_cons, List.mem_flatMap, List.all_eq_true]
        constructor
        · rintro (q | ⟨k, hk, hm⟩)
          · exact absurd q.symm hr
          · refine Bool.eq_false_iff.mpr fun a => ?_
            have := List.all_eq_true.mp a k hk
            rw [(ih k).1 hm] at this; cases this
        · intro h w
          have each : ∀ k ∈ e.on, r ∉ ground es k := fun k hk q => h (.inr ⟨k, hk, q⟩)
          refine ⟨fun k hk => ((ih k).2 (each k hk) (w k hk)).1, ?_⟩
          congr 1
          have : ∀ l : List String, (∀ k ∈ l, k ∈ e.on) → l.flatMap (ground (es.filter (·.name ≠ r))) = l.flatMap (ground es) := by
            intro l; induction l with
            | nil => intro _; rfl
            | cons k l il =>
              intro hl
              have hk := hl k (by simp)
              rw [List.flatMap_cons, List.flatMap_cons, ((ih k).2 (each k hk) (w k hk)).2, il fun k hk => hl k (by simp [hk])]
          exact this _ fun _ h => h
      · simpa only [old_ground hn] using ih n

/-- **a correction reaches everything that rests on the record, and nothing else.** -/
theorem correction_reaches {allowed : List String} {b b' : Book} {m : Entry} {r : Retraction} (h : b.add allowed m = .ok b') (hm : m.what = .wrong r)
    {o : Entry} (ho : find b.entries r.record = some o) (hw : o.maker = m.maker) {n : String} (hn : has b.entries n = true) :
    stands b'.entries n = true ↔ stands b.entries n = true ∧ r.record ∉ ground b.entries n := by
  obtain ⟨hr, rfl⟩ := added h
  obtain ⟨_, t, l, _, _⟩ := (rules_are_the_principles ..).mp hr
  have hne : m.name ≠ n := fun q => by simp_all [leadsToMaker]
  have hs : r.who = m.maker := by simp_all [tagged, Entry.signedInside]
  have : fallen (marks (m :: b.entries)) = r.record :: fallen (marks b.entries) := by
    simp [marks, hm, ho, fallen, hw, hs]
  simp only [stands, old_ground hne, this, Bool.and_eq_true, List.all_eq_true, List.contains_cons, Bool.not_or, Bool.not_eq_true',
    beq_eq_false_iff_ne]
  constructor
  · rintro ⟨w, f⟩; exact ⟨⟨w, fun x hx => (f x hx).2⟩, fun hx => (f _ hx).1 rfl⟩
  · rintro ⟨⟨w, f⟩, hx⟩; exact ⟨w, fun x hx' => ⟨fun q => hx (q ▸ hx'), f x hx'⟩⟩

/-- what anybody else says against a record is kept, and changes nothing by itself. -/
theorem objection_changes_nothing {allowed : List String} {b b' : Book} {m : Entry} {r : Retraction} (h : b.add allowed m = .ok b') (hm : m.what = .wrong r)
    {o : Entry} (ho : find b.entries r.record = some o) (hw : o.maker ≠ m.maker) {n : String} (hn : has b.entries n = true) :
    r ∈ objections (marks b'.entries) ∧ stands b'.entries n = stands b.entries n := by
  obtain ⟨hr, rfl⟩ := added h
  obtain ⟨_, t, l, _, _⟩ := (rules_are_the_principles ..).mp hr
  have hne : m.name ≠ n := fun q => by simp_all [leadsToMaker]
  have hs : r.who = m.maker := by simp_all [tagged, Entry.signedInside]
  have hw' : ¬ m.maker = o.maker := fun q => hw q.symm
  constructor
  · simp [marks, hm, ho, objections, hs, hw']
  · simp [stands, old_ground hne, marks, hm, ho, fallen, hs, hw']

/-! ## Principle 1: what isn't proved never looks proved -/

/-- only what Lean proved, and what rests on no program's run, on nothing wrong and on nothing missing, is called proved. -/
theorem proved_means {allowed : List String} {es : List Entry} {e : Entry} (h : status allowed es e = .proved) :
    e.isProved allowed = true ∧ stands es e.name = true ∧ ∀ n ∈ ground es e.name, ∀ x, find es n = some x → x.isRun = false := by
  unfold status at h; repeat' split at h
  all_goals first | cases h | skip
  next a _ _ d f =>
  refine ⟨by simpa using d, by simpa using a, fun n hn x hx => ?_⟩
  simp only [List.any_eq_true, not_exists, not_and] at f
  simpa [hx] using f n hn

/-- **a recorded run never counts as proved**, and neither does what rests on it. -/
theorem run_is_never_proved {allowed : List String} {es : List Entry} {e x : Entry} {n : String} (hx : find es n = some x) (r : x.isRun = true)
    (h : n ∈ ground es e.name) : status allowed es e ≠ .proved := fun p => by
  have := (proved_means p).2.2 n h x hx; simp_all

/-- a record isn't called proved, whatever it holds. -/
theorem record_is_never_proved {allowed : List String} {es : List Entry} {e : Entry} (h : e.isRecord = true) : status allowed es e ≠ .proved := fun p => by
  have := (proved_means p).1
  unfold Entry.isRecord at h; unfold Entry.isProved at this
  split at h <;> simp_all

/-! ## Answers -/

/-- **an accepted answer meets its challenge**: Lean accepts a proof of exactly that challenge from the allowed assumptions alone, somebody
    certified the challenge as it stands there, and everything below the answer is there and not marked as wrong. -/
theorem accepted_meets {allowed : List String} {es : List Entry} {e : Entry} {challenge : String} (h : accepted allowed es e challenge = true) :
    (∃ l, e.what = .proof l (some challenge) ∧ ∀ x ∈ l, x ∈ allowed) ∧
    (∃ c, certification es challenge = some c ∧ c.fingerprint = ((find es challenge).map (·.fingerprint)).getD "") ∧ stands es e.name = true := by
  simp only [accepted, Bool.and_eq_true, Option.isNone_iff_eq_none, accepted_means] at h
  obtain ⟨s, c, x, a, _, _⟩ := h
  refine ⟨?_, c, s⟩
  simp only [answerTo, certificate] at x a
  split at x
  · next l c' q => simp only [q] at a; exact ⟨l, by rw [q, eq_of_beq x], a⟩
  · cases x

/-- a mark by the maker of a record ends every accepted answer that rests on it. -/
theorem correction_ends_answers {allowed : List String} {b b' : Book} {m e : Entry} {r : Retraction} {challenge : String}
    (h : b.add allowed m = .ok b') (hm : m.what = .wrong r) {o : Entry} (ho : find b.entries r.record = some o) (hw : o.maker = m.maker)
    (hn : has b.entries e.name = true) (hr : r.record ∈ ground b.entries e.name) : accepted allowed b'.entries e challenge = false := by
  cases q : accepted allowed b'.entries e challenge with
  | false => rfl
  | true => exact absurd hr ((correction_reaches h hm ho hw hn).mp (accepted_meets q).2.2).2

/-! ## What follows for the records themselves

Here a claim is about recorded values, whatever they are. Taken on trust: that a program reports an exact proof only when there is one
(`honest`), and that a certificate names every record that the claim rests on (`rests`), as `certificate_is_right` says of ours. -/

/-- a claim that depends on no other recorded values than these. -/
def RestsOn {Value : Type} (claim : (String → Value) → Prop) (names : List String) : Prop :=
  ∀ old new : String → Value, (∀ n ∈ names, old n = new n) → (claim old ↔ claim new)

/-- an accepted answer meets its challenge on the records, whoever made it. -/
theorem accepted_holds {Value : Type} {meets : (String → Value) → Prop} {recorded : String → Value} {allowed : List String} {a : Answer}
    (honest : a.exact = true → (∀ x ∈ a.certificate.axioms, x ∈ allowed) → meets recorded) (h : a.refusal allowed = none) : meets recorded :=
  have h := (accepted_means allowed a).mp h
  honest h.2.1 h.2.2.1

/-- an answer that is still accepted after corrections holds on the corrected records, if only records marked as wrong were changed. -/
theorem accepted_survives {Value : Type} {meets : (String → Value) → Prop} {recorded corrected : String → Value} {allowed : List String} {a : Answer}
    (honest : a.exact = true → (∀ x ∈ a.certificate.axioms, x ∈ allowed) → meets recorded) (rests : RestsOn meets a.certificate.records)
    (marked : ∀ n, n ∉ a.wrong → recorded n = corrected n) (h : a.refusal allowed = none) : meets corrected :=
  (rests recorded corrected fun n hn => marked n (((accepted_means allowed a).mp h).2.2.2.1 n hn)).mp (accepted_holds honest h)

/-- an answer that rests on a record marked as wrong isn't accepted. -/
theorem wrong_record_ends_it {allowed : List String} {a : Answer} {r : String} (names : r ∈ a.certificate.records) (marked : r ∈ a.wrong) :
    a.refusal allowed ≠ none := fun h => ((accepted_means allowed a).mp h).2.2.2.1 r names marked

/-- a record that a claim doesn't rest on can hold any mistake, and the claim stays as it was. -/
theorem others_cannot_break {Value : Type} {claim : (String → Value) → Prop} {names : List String} (rests : RestsOn claim names) {r : String} (hr : r ∉ names)
    {right mistaken : String → Value} (same : ∀ n, n ≠ r → right n = mistaken n) : claim right ↔ claim mistaken :=
  rests _ _ fun n hn => same n fun q => hr (q ▸ hn)

/-- new evidence is not a correction: "nothing recorded so far reaches fifty" can end when a record is added, though no old one changes. No mark
    announces it. -/
theorem new_evidence_can_overturn : ∃ old added : List Nat, (∀ x ∈ old, x < 50) ∧ ¬ ∀ x ∈ old ++ added, x < 50 := ⟨[2], [96], by decide, by decide⟩

/-- so a challenge about everything found should name its day. What holds of all that was posted up to that day stays so, whatever comes later. -/
theorem fixed_day_stays {α : Type} (posted : α → Nat) (day : Nat) {old added : List α} (later : ∀ x ∈ added, day < posted x)
    {claim : List α → Prop} (h : claim (old.filter (posted · ≤ day))) : claim ((old ++ added).filter (posted · ≤ day)) := by
  have e : added.filter (posted · ≤ day) = [] := List.filter_eq_nil_iff.mpr fun x h => by have := later x h; simp; omega
  rw [List.filter_append, e, List.append_nil]; exact h

/-! ## Moving a step inside

A step that only stands in a record, such as what a program worked out, can be replaced by a proof of the same thing. -/

/-- the same entry under a new name, resting on `new` wherever it used `old`. -/
def Entry.moved (e : Entry) (name old new : String) : Entry := { e with name := name, on := e.on.map fun k => if k = old then new else k }

/-- **after the move the result no longer rests on the old record, and it rests on nothing new but what the proof uses.** The old record must
    not come in by another way too: neither the proof nor anything else that the result uses may rest on it.

    This doesn't say that there are fewer mistakes in all. A proof that rests on more records, or on worse ones, brings theirs along. -/
theorem moving_inside {es : List Entry} {e : Entry} {name old new : String} (he : ground es e.name = e.name :: e.on.flatMap (ground es))
    (hp : old ∉ ground es new) (ho : ∀ k ∈ e.on, k ≠ old → old ∉ ground es k) (hn : name ≠ old) :
    old ∉ ground (e.moved name old new :: es) name ∧
    ∀ m ∈ ground (e.moved name old new :: es) name, m = name ∨ m ∈ ground es e.name ∨ m ∈ ground es new := by
  simp only [ground, Entry.moved, ↓reduceIte, he, List.mem_cons, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (q | ⟨_, ⟨k, hk, rfl⟩, h⟩)
    · exact hn q.symm
    · split at h
      · exact hp h
      · next q => exact ho k hk q h
  · rintro m (q | ⟨_, ⟨k, hk, rfl⟩, h⟩)
    · exact .inl q
    · split at h
      · exact .inr (.inr h)
      · exact .inr (.inl (.inr ⟨k, hk, h⟩))

/-- so a mistake in the old record can no longer reach the result: when its maker marks it as wrong, the result stands as before. -/
theorem moved_is_safe {allowed : List String} {b b' : Book} {m o : Entry} {r : Retraction} {name : String} (h : b.add allowed m = .ok b')
    (hm : m.what = .wrong r) (ho : find b.entries r.record = some o) (hw : o.maker = m.maker) (hn : has b.entries name = true)
    (hr : r.record ∉ ground b.entries name) (hs : stands b.entries name = true) : stands b'.entries name = true :=
  (correction_reaches h hm ho hw hn).mpr ⟨hs, hr⟩

/-! ## The principles don't contradict each other -/

namespace Example

/-- an entry by Ann. -/
def ann (name : String) (on : List String) (what : What) : Entry := ⟨name, "f-" ++ name, "ann", "ann", on, what⟩

/-- frogs that Ann counted, dice that a program threw, two challenges that she certified, and an answer to each. -/
def first : List Entry := [
  ann "counts" [] (.record ⟨"none", "2026-12-29", "person: by ear", "ann"⟩),
  ann "dice" [] (.record ⟨"none", "2026-12-29", "run: python dice.py", "ann"⟩),
  ann "Lively" [] .definition,
  ann "FindLively" ["Lively"] .challenge,
  ann "Sevens" ["dice"] .challenge,
  ann "c1" [] (.certified ⟨"FindLively", "f-FindLively", "ann", "2026-12-29"⟩),
  ann "c2" [] (.certified ⟨"Sevens", "f-Sevens", "ann", "2026-12-29"⟩),
  ann "north" ["Lively", "counts"] (.proof ["propext"] (some "FindLively")),
  ann "often" ["Sevens"] (.proof [] (some "Sevens"))]

/-- later she finds that her counting was wrong. -/
def later : Entry := ann "m" [] (.wrong ⟨"counts", "the ear was cold", "ann", "2026-12-30", none⟩)

/-- take all of these in, one after the other. -/
def all (b : Book) (l : List Entry) : Except String Book := l.foldlM (Book.add leansAxioms) b

/-- what a reader is told of these two, and whether each is accepted. -/
def told (es : List Entry) : List (Status × Bool) :=
  [("north", "FindLively"), ("often", "Sevens")].filterMap fun (n, c) => (find es n).map fun e => (status leansAxioms es e, accepted leansAxioms es e c)

/-- there are records, a run, definitions, certified challenges, accepted answers and a correction that all keep the principles together. The answer from
    the dice is accepted as one about a run, and only the answer that rests on the wrong record falls. -/
theorem they_agree : ((all ⟨[], []⟩ first).toOption.map fun b => told b.entries) = some [(.proved, true), (.fromRun, true)] ∧
    ((all ⟨[], []⟩ (first ++ [later])).toOption.map fun b => told b.entries) = some [(.fallen, false), (.fromRun, true)] := by
  constructor <;> decide +kernel

end Example

end Organum.Standard

/-- how this file came in. -/
def Organum.Principles_intake : Organum.Intake :=
  { source := "none", entered := "2026-12-29", route := "manual", submitter := "Daesere" }
