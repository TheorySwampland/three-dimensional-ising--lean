import Lean

/-! Read-only cost probes on existing elaborated terms. A fresh temporary
environment is discarded after each budgeted check. This executable
is never part of any proof or Comparator configuration. -/

open Lean

partial def normalized (e : Expr) : Expr :=
  e.replace fun
    | .mdata _ b => some (normalized b)
    | .letE n a v b true => some (normalized (.letE n a v b false))
    | _ => none

partial def shape (e : Expr) (n : Nat) : List String :=
  if n == 0 then [] else
  match e with
  | .lam _ _ b _ => "λ" :: shape b (n-1)
  | .letE _ _ _ b nd => (if nd then "h" else "L") :: shape b (n-1)
  | .app .. => [toString e.getAppFn.constName?, toString e.getAppNumArgs]
  | .mdata _ b => shape b n
  | _ => ["?"]

def probe (env : Environment) (e : TheoremVal) (limit : Nat) (norm : Bool) : IO Unit := do
  let name := Name.str e.name (if norm then "_costExport" else "_costOriginal")
  let ty := if norm then normalized e.type else e.type
  let body := if norm then normalized e.value else e.value
  let d := Declaration.thmDecl { e with name, type := ty, value := body, all := [name] }
  let pre ← IO.getNumHeartbeats
  let start ← IO.monoMsNow
  let st := match env.toKernelEnv.addDeclCore limit.toUSize 0 d none with
    | .ok _ => "ok"
    | .error .deterministicTimeout => "budget"
    | .error _ => "exception"
  IO.println s!"{name}: {st}  {(← IO.getNumHeartbeats)-pre} allocations  {(← IO.monoMsNow)-start}ms"
  (← IO.getStdout).flush

def main (args : List String) : IO Unit := do
  let mod :: beats :: targets := args | throw <| IO.userError "module, budget and names required"
  initSearchPath (← findSysroot)
  let env ← importModules #[{ module := mod.toName }] {}
  if targets.isEmpty then
    for modName in env.header.moduleNames, data in env.header.moduleData do
      if modName == mod.toName then
        for name in data.constNames do
          if let some (.thmInfo t) := env.find? name then
            IO.println s!"{name} {String.intercalate "" (shape t.value 75)}"
            probe env t beats.toNat! true
  for n in targets do
    let some (.thmInfo t) := env.find? n.toName | IO.println s!"missing {n}"; continue
    IO.println s!"{n} {String.intercalate "" (shape t.value 75)}"
    probe env t beats.toNat! true
    probe env t beats.toNat! false
