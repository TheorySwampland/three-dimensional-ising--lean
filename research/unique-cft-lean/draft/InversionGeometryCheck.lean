import UniqueCFT.Geometry.LoopFamily
import UniqueCFT.Geometry.LoopRadiusTest
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let env ← getEnv
  for mod in env.allImportedModuleNames do
    if mod == `Reference || (mod.toString.splitOn ".").contains "Challenge" then
      throwError "Unexpected reference module: {mod}"
  let results : Array Name := #[
    ``UniqueCFT.Geometry.NormalSlope.angle_ratio,
    ``UniqueCFT.Geometry.FourArc.midpoint_defect_factored,
    ``UniqueCFT.Geometry.FourArc.slope₁,
    ``UniqueCFT.Geometry.FourArc.slope₃,
    ``UniqueCFT.Geometry.FourArc.normal_balance,
    ``UniqueCFT.Geometry.FourArc.closure,
    ``UniqueCFT.Geometry.FourArc.eventually_turns,
    ``UniqueCFT.Geometry.GraphSpan.adjacent,
    ``UniqueCFT.Geometry.arcPath_deriv,
    ``UniqueCFT.Geometry.FourArc.eventually_simple,
    ``UniqueCFT.Geometry.FourArc.eventually_arm_bound,
    ``UniqueCFT.Geometry.FourArc.eventually_chainBulk,
    ``UniqueCFT.Geometry.FourArc.coefficient_slope,
    ``UniqueCFT.Geometry.FourArc.eliminate_pressure,
    ``UniqueCFT.Geometry.RepairMeasurement.torque_eq,
    ``UniqueCFT.Geometry.AngularPressure.moment_eq,
    ``UniqueCFT.Geometry.JointPressure.torque_eq,
    ``UniqueCFT.Geometry.RepairPressure.eventually_valid,
    ``UniqueCFT.Geometry.RepairSample.eventually_torque_bound,
    ``UniqueCFT.Geometry.ArcTail.truncation,
    ``UniqueCFT.Geometry.SineReference.split,
    ``UniqueCFT.Geometry.SineReference.bound,
    ``UniqueCFT.Geometry.SineControl.replace,
    ``UniqueCFT.Geometry.RepairTest.measured_torque,
    ``UniqueCFT.Geometry.PressureControl.repair_error,
    ``UniqueCFT.Geometry.RepairComparison.error,
    ``UniqueCFT.Geometry.RepairTransfer.balance,
    ``UniqueCFT.Geometry.defect_limit,
    ``UniqueCFT.Geometry.endpoint_limit,
    ``UniqueCFT.Geometry.LoopMeasurement.balance_zero,
    ``UniqueCFT.Geometry.LoopMeasurement.half_potential,
    ``UniqueCFT.Geometry.LoopTrace.of_test,
    ``UniqueCFT.Geometry.LoopTrace.difference,
    ``UniqueCFT.Geometry.LoopExperiment.trace,
    ``UniqueCFT.Geometry.LoopExperiment.difference,
    ``UniqueCFT.Geometry.Radius.det_inner,
    ``UniqueCFT.Geometry.Radius.det_lower,
    ``UniqueCFT.Geometry.Radius.det_outer,
    ``UniqueCFT.Geometry.Radius.change,
    ``UniqueCFT.Geometry.Radius.integrable,
    ``UniqueCFT.Geometry.Radius.exists_near,
    ``UniqueCFT.Geometry.Radius.Test.pairs,
    ``UniqueCFT.Geometry.Radius.Test.pull,
    ``UniqueCFT.Geometry.Segment.Steps.diff,
    ``UniqueCFT.Geometry.loop_telescope,
    ``UniqueCFT.Geometry.LoopEntropy.close,
    ``UniqueCFT.Geometry.LoopEntropy.disk_sum,
    ``UniqueCFT.Geometry.LoopEntropy.increment,
    ``UniqueCFT.Geometry.Cap.split,
    ``UniqueCFT.Geometry.Cap.interior_diff,
    ``UniqueCFT.Geometry.CapPressure.speed_sub,
    ``UniqueCFT.Geometry.LoopSweep.balanced,
    ``UniqueCFT.Geometry.Cap.shell_bound,
    ``UniqueCFT.Geometry.LoopSweep.Controlled.increment,
    ``UniqueCFT.Geometry.LoopColumn.increment,
    ``UniqueCFT.Geometry.LoopColumn.Sample.bounds,
    ``UniqueCFT.Geometry.WindowControl.dyadic,
    ``UniqueCFT.Geometry.WindowControl.delete,
    ``UniqueCFT.Geometry.WindowControl.difference,
    ``UniqueCFT.Geometry.LoopFamily.difference,
    ``UniqueCFT.Geometry.LoopExperiment.difference_of_fixed]
  for decl in results do
    let axioms ← collectAxioms decl
    for ax in axioms do
      unless allowed.contains ax do
        throwError "Unexpected axiom {ax} in {decl}"
    IO.println s!"OK {decl} {axioms}"
  IO.println s!"Checked {results.size} declarations, {env.allImportedModuleNames.size} imports."
