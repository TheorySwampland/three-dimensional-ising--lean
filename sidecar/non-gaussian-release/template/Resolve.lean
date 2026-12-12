import Lake
import Lake.Load.Workspace

/- Inspect Lake's module resolution without compiling, evaluating or importing project code. -/
open Lake

def main : IO Unit := do
  let (_, some lean, some lake) ← findInstall?
    | throw <| IO.userError "Lean and Lake must be installed together"
  let env ← (Env.compute lake lean none (some true)).toIO IO.userError
  let some ws ← (loadWorkspaceRoot { lakeEnv := env, wsDir := ← IO.currentDir }).toBaseIO
    | throw <| IO.userError "Cannot load TOML configuration"
  let mut count := 0
  for lib in ws.root.leanLibs do
    for item in ← lib.getModuleArray do
      let some found := ws.findModule? item.name
        | throw <| IO.userError s!"Unknown module {item.name}"
      unless found.lib.name == lib.name && (← found.leanFile.pathExists) do
        throw <| IO.userError s!"Source resolution failed for {item.name}"
      IO.println s!"{item.name}\t{lib.name}\t{lib.config.srcDir}"
      count := count + 1
  unless count == 846 do
    throw <| IO.userError s!"Expected 846 library modules, got {count}"
