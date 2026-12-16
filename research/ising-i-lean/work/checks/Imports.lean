import IsingI
import Lean.Elab.Command

open Lean in
set_option maxHeartbeats 8000000 in
run_cmd do
  for n in (← getEnv).allImportedModuleNames do
    IO.println n
