import Lean
open Lean Meta

/-! Entry index. Usage: `lake env lean --run scripts/Entries.lean Organum.A Organum.B ...`

Each file `Organum/X.lean` is one contribution: any number of declarations
sharing one `Intake` (`X_intake`; records also carry their own). Everything is
read from the kernel's data, not from the text. Prints one JSON line per file,
then one per declaration the author wrote (instances and what Lean generates,
such as constructors and projections, are left out):

* `kind`: `record` (its type is `Record α` for some `α`),
  `claim` (a theorem), `retraction` (type `Retraction`), else `word`;
* `axioms`: as `#print axioms` lists them;
* `records`: for a claim, every record it reaches through any chain of
  definitions and proofs, and whatever makes one on the way that nobody entered: its certificate;
* `words`: for a claim, every definition and instance outside Core that its statement
  reaches: what a reader must know to know what it says. An instance can give an
  ordinary symbol such as `/` another meaning, so instances are listed too;
* `intake`: a record's own; `retracts`: a retraction's target, with its `reason`, `who`, `day` and
  `replacement` (empty if there is none);
* `lines`: where the declaration sits in its file; `doc`: the words above it;
* `errors`: anything the kernel data shows is wrong. -/

/-- a record is a value whose type comes down to `Record α`, under whatever name that type goes. -/
def isRecord (env : Environment) (ci : ConstantInfo) : Bool :=
  !(ci matches .thmInfo _) && (ci.type.isAppOf `Organum.Record ||
    match Kernel.whnf env {} ci.type with | .ok t => t.isAppOf `Organum.Record | .error _ => false)

/-- the records written out inside an expression. -/
partial def writtenOut (e : Expr) : StateM (Std.HashSet Expr × Array Expr) Unit := do
  if (← get).1.contains e then return
  modify fun (s, o) => (s.insert e, o)
  match e with
  | .app .. =>
    if e.getAppFn.isConstOf `Organum.Record.mk then modify fun (s, o) => (s, o.push e) else writtenOut e.getAppFn
    for a in e.getAppArgs do writtenOut a
  | .const `Organum.Record.mk _ => modify fun (s, o) => (s, o.push e)
  | .lam _ t b _ | .forallE _ t b _ => writtenOut t; writtenOut b
  | .letE _ t v b _ => writtenOut t; writtenOut v; writtenOut b
  | .mdata _ e | .proj _ _ e => writtenOut e
  | _ => return

/-- a value without the `let`s in front of it that it doesn't use, such as those that say what a record was made from. -/
partial def withoutLets : Expr → Expr
  | e@(.letE _ _ _ b _) => if b.hasLooseBVar 0 then e else withoutLets (b.lowerLooseBVars 1 1)
  | .mdata _ e => withoutLets e
  | e => e

/-- of all that is behind a declaration, what makes a record without being one: nobody entered that. Writing out a record that is there
    too, as Lean does in some proofs, makes nothing new. What comes with Organum's own `Core` is left out, by the file it is in. -/
def makesRecord (env : Environment) (behind : List Name) : List Name :=
  let there := (behind.filterMap fun n => (env.find? n).bind fun c => if isRecord env c then c.value? (allowOpaque := true) else none).map withoutLets
  behind.filter fun n => env.getModuleIdxFor? n != env.getModuleIdx? `Organum.Core && match env.find? n with
    | some c => !isRecord env c && match c.value? (allowOpaque := true) with
      | some v => v.getUsedConstants.contains `Organum.Record.mk && ((writtenOut v).run ({}, #[])).2.2.any (!there.contains ·)
      | none => false
    | none => false

/-- a declaration the author wrote, as opposed to one Lean generated. -/
def isAuthored (env : Environment) (n : Name) : MetaM Bool := do
  if (← findDeclarationRanges? n).isNone then return false   -- generated, e.g. `injEq`
  let generated (m : Name) := match env.find? m with
    | some (.ctorInfo _) | some (.recInfo _) => true
    | _ => m.isInternalDetail || isPrivateName m || isAuxRecursor env m ||
      isNoConfusion env m || (env.getProjectionFnInfo? m).isSome || isInstanceCore env m
  return !generated n && !(isInstanceCore env n.getPrefix)

/-- whether `n` comes with Lean itself, so that it can't rest on a record. -/
def isLeans (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => [`Init, `Std, `Lean, `Lake].contains env.header.moduleNames[idx.toNat]!.getRoot
  | none => false

/-- every constant reachable from `n` through types and values, whatever its name, leaving out Lean's own. -/
partial def reach (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n || isLeans env n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  let used := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]) ++
    (match ci with | .inductInfo i => i.ctors.toArray | _ => #[])
  for m in used do reach env m

/-- the string a term reduces to, if it reduces to a literal. -/
def str (e : Expr) : MetaM String := do
  match ← whnf e with
  | .lit (.strVal s) => return s
  | _ => return "<not a literal>"

def intakeJson (i : Expr) : MetaM Json := do
  let f (fld : Name) := do str (← mkAppM (`Organum.Intake ++ fld) #[i])
  return Json.mkObj [("source", ← f `source), ("entered", ← f `entered),
    ("route", ← f `route), ("submitter", ← f `submitter)]

def decl (env : Environment) (mod n : Name) (ci : ConstantInfo) : MetaM Json := do
  let kind :=
    if isRecord env ci then "record" else match ci with
    | .thmInfo _ => "claim"
    | _ => if ci.type == mkConst `Organum.Retraction then "retraction" else "word"
  let doc ← findDocString? env n
  let lines := match ← findDeclarationRanges? n with
    | some r => [r.range.pos.line, r.range.endPos.line] | none => []
  let mut fields : List (String × Json) :=
    [("name", toJson n.toString), ("module", toJson mod.toString), ("kind", toJson kind),
     ("axioms", toJson ((← collectAxioms n).toList.map toString)), ("lines", toJson lines), ("doc", toJson (doc.getD "")),
     ("errors", toJson (if doc.isNone then ["needs a docstring"] else []))]
  if kind == "claim" then
    let ((), seen) := (reach env n).run {}
    let records := seen.toList.filter (fun m => (env.find? m).any (isRecord env)) ++ makesRecord env seen.toList
    let core := env.getModuleIdx? `Organum.Core
    let ((), said) := (ci.type.getUsedConstants.forM (reach env)).run {}
    let mut words : List Name := []
    for m in said.toList do
      let some mi := env.find? m | continue
      if env.getModuleIdxFor? m == core || isRecord env mi || mi matches .thmInfo _ then continue
      if isInstanceCore env m || (← isAuthored env m) then words := m :: words
    fields := fields ++ [("records", toJson (records.map toString)), ("words", toJson (words.reverse.map toString))]
  if kind == "record" then
    let c ← mkConstWithLevelParams n
    fields := fields ++ [("intake", ← intakeJson (← mkAppM `Organum.Record.intake #[c]))]
  if kind == "retraction" then
    fields := fields ++
      [("retracts", toJson (← str (← mkAppM `Organum.Retraction.record #[mkConst n]))),
       ("reason", toJson (← str (← mkAppM `Organum.Retraction.reason #[mkConst n]))),
       ("who", toJson (← str (← mkAppM `Organum.Retraction.who #[mkConst n]))),
       ("day", toJson (← str (← mkAppM `Organum.Retraction.day #[mkConst n]))),
       ("replacement", toJson (← str (← mkAppM ``Option.getD #[← mkAppM `Organum.Retraction.replacement #[mkConst n], mkStrLit ""])))]
  return Json.mkObj fields

def contribution (env : Environment) (mod : Name) : MetaM Unit := do
  let some idx := env.getModuleIdx? mod | return
  let intake := mod.appendAfter "_intake"
  let mut decls : Array Json := #[]
  let mut needsIntake := false
  for n in env.header.moduleData[idx.toNat]!.constNames do
    if n == intake || !(← isAuthored env n) then continue
    let some ci := env.find? n | continue
    if !isRecord env ci then needsIntake := true
    decls := decls.push (← decl env mod n ci)
  let it ← match env.find? intake with
    | some _ => intakeJson (mkConst intake)
    | none => pure Json.null
  let errors := if needsIntake && it.isNull then [s!"no {intake}"] else []
  IO.println (Json.mkObj [("module", toJson mod.toString), ("intake", it),
    ("errors", toJson errors)]).compress
  for d in decls do IO.println d.compress

-- `unsafe` only to load the import-time state that marks instances; entries
-- cannot declare `initialize`, so this runs no contributor's code.
unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  enableInitializersExecution
  let mods := args.map String.toName
  -- importing every file together also fails on two files declaring one name
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (trustLevel := 1024) (loadExts := true)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let act : MetaM Unit := do
    for mod in mods do
      if mod != `Organum.Core then contribution env mod
  discard <| (act.run' {} {}).toIO ctx {env}
