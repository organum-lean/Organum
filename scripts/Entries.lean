import Lean
open Lean Meta

/-! Entry index. Usage: `lake env lean --run scripts/Entries.lean Organum.A Organum.B ...`

Each file `Organum/X.lean` is one contribution: any number of declarations
sharing one `Intake` (`X_intake`; records also carry their own). Everything is
read from the kernel's data, not from the text. Prints one JSON line per file,
then one per declaration the author wrote (instances and what Lean generates,
such as constructors and projections, are left out):

* `kind`: `record` (its type is a structure with an `intake` field),
  `claim` (a theorem), `retraction` (type `Retraction`), else `word`;
* `axioms`: as `#print axioms` lists them;
* `blocks`: for a claim, every record it reaches through any chain of
  definitions and proofs: its certificate;
* `intake`, `warrant`: a record's own; `retracts`: a retraction's target;
* `lines`: where the declaration sits in its file;
* `errors`: anything the kernel data shows is wrong. -/

/-- a record is a constant whose type is a structure with an `intake` field. -/
def isRecord (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci.type with
  | .const s _ => isStructure env s && (getStructureFields env s).contains `intake
  | _ => false

/-- a declaration the author wrote, as opposed to one Lean generated. -/
def isAuthored (env : Environment) (n : Name) : MetaM Bool := do
  if (← findDeclarationRanges? n).isNone then return false   -- generated, e.g. `injEq`
  let generated (m : Name) := match env.find? m with
    | some (.ctorInfo _) | some (.recInfo _) => true
    | _ => m.isInternalDetail || isPrivateName m || isAuxRecursor env m ||
      isNoConfusion env m || (env.getProjectionFnInfo? m).isSome || isInstanceCore env m
  return !generated n && !(isInstanceCore env n.getPrefix)

/-- every Organum constant reachable from `n` through types and values. -/
partial def reach (env : Environment) (n : Name) : StateM NameSet Unit := do
  if (← get).contains n || !(`Organum).isPrefixOf n then return
  modify (·.insert n)
  let some ci := env.find? n | return
  let used := ci.type.getUsedConstants ++
    ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])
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
     ("axioms", toJson ((← collectAxioms n).toList.map toString)), ("lines", toJson lines),
     ("errors", toJson (if doc.isNone then ["needs a docstring"] else []))]
  if kind == "claim" then
    let ((), seen) := (reach env n).run {}
    let blocks := seen.toList.filter (fun m => (env.find? m).any (isRecord env))
    fields := fields ++ [("blocks", toJson (blocks.map toString))]
  if kind == "record" then
    let s := ci.type.constName!
    fields := fields ++ [("intake", ← intakeJson (← mkAppM (s ++ `intake) #[mkConst n]))]
    if (getStructureFields env s).contains `warrant then
      let w ← whnf (← mkAppM (s ++ `warrant) #[mkConst n])
      fields := fields ++ [("warrant", toJson w.constName!.toString)]
  if kind == "retraction" then
    fields := fields ++
      [("retracts", toJson (← str (← mkAppM `Organum.Retraction.record #[mkConst n])))]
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
