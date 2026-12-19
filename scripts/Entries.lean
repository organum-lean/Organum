import Lean
open Lean Meta

/-! Entry index. Usage: `lake env lean --run scripts/Entries.lean Organum.A Organum.B ...`

For each entry module `Organum.X` (every file but Core), prints one JSON line
about the entry `Organum.X`, read from the kernel's data, not from the text:

* `kind`: `record` (its type is a structure with an `intake` field),
  `claim` (a theorem), `retraction` (type `Retraction`), else `word`;
* `axioms`: as `#print axioms` lists them;
* `blocks`: for a claim, every record it reaches through any chain of
  definitions and proofs: its certificate;
* `intake`: the four `Intake` strings (the record's field, or `X_intake`);
* `warrant`, `retracts`: for records and retractions;
* `errors`: anything the kernel data shows is wrong with the entry. -/

/-- a record is a constant whose type is a structure with an `intake` field. -/
def isRecord (env : Environment) (ci : ConstantInfo) : Bool :=
  match ci.type with
  | .const s _ => isStructure env s && (getStructureFields env s).contains `intake
  | _ => false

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

def entry (env : Environment) (mod : Name) : MetaM Json := do
  let n := mod   -- file Organum/X.lean declares Organum.X
  let some ci := env.find? n
    | return Json.mkObj [("name", toJson n.toString), ("errors", toJson [s!"declares no {n}"])]
  let mut errors : Array String := #[]
  let recd := isRecord env ci
  let kind :=
    if recd then "record" else match ci with
    | .thmInfo _ => "claim"
    | _ => if ci.type == mkConst `Organum.Retraction then "retraction" else "word"
  -- no other record may hide in the file (e.g. a private one)
  if let some idx := env.getModuleIdx? mod then
    for m in env.header.moduleData[idx.toNat]!.constNames do
      if m != n then
        if let some c := env.find? m then
          if isRecord env c then errors := errors.push s!"extra record {m}"
  let axs := (← collectAxioms n).toList.map toString
  let mut fields : List (String × Json) :=
    [("name", toJson n.toString), ("kind", toJson kind), ("axioms", toJson axs),
     ("doc", toJson (← findDocString? env n))]
  if kind == "claim" then
    let ((), seen) := (reach env n).run {}
    let blocks := seen.toList.filter (fun m => (env.find? m).any (isRecord env))
    fields := fields ++ [("blocks", toJson (blocks.map toString))]
  if recd then
    let s := ci.type.constName!
    let r := mkConst n
    fields := fields ++ [("intake", ← intakeJson (← mkAppM (s ++ `intake) #[r]))]
    if (getStructureFields env s).contains `warrant then
      let w ← whnf (← mkAppM (s ++ `warrant) #[r])
      fields := fields ++ [("warrant", toJson w.constName!.toString)]
  else
    match env.find? (n.appendAfter "_intake") with
    | some _ => fields := fields ++ [("intake", ← intakeJson (mkConst (n.appendAfter "_intake")))]
    | none => errors := errors.push s!"no {n}_intake"
  if kind == "retraction" then
    fields := fields ++ [("retracts", toJson (← str (← mkAppM `Organum.Retraction.record #[mkConst n])))]
  return Json.mkObj (fields ++ [("errors", toJson errors)])

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let mods := args.map String.toName
  let env ← importModules ((mods.map ({module := ·})).toArray) {} (trustLevel := 1024)
  let ctx : Core.Context := {fileName := "", fileMap := default, maxHeartbeats := 0}
  let act : MetaM Unit := do
    for mod in mods do
      if mod != `Organum.Core then IO.println (← entry env mod).compress
  discard <| (act.run' {} {}).toIO ctx {env}
