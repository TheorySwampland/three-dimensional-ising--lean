-- Development-only audit. These extra branches are not imported by the v2 solution.
import StressTensor.Affine.Audit
import StressTensor.Affine.Chaos.Verify
import StressTensor.Affine.Collision.Verify
import StressTensor.Affine.Edge.Verify
import StressTensor.Affine.Exchange.Verify
import StressTensor.Affine.Locality.Coupling.Verify
import StressTensor.Affine.Norm.Scalar.Verify
import StressTensor.Affine.Norm.Verify
import StressTensor.Affine.Partition.Support.Verify
import StressTensor.Affine.Partition.Verify
import StressTensor.Affine.Posterior.Verify
import StressTensor.Affine.Replica.Audit
import StressTensor.Affine.Rotated.Index.Audit
import StressTensor.Affine.Rotated.Verify
import StressTensor.Affine.Shell.Verify
import StressTensor.Affine.Translation.Verify
import StressTensor.Agreement.Verify
import StressTensor.Bump.Audit
import StressTensor.Bump.Uniform.Audit
import StressTensor.Charge.Verify
import StressTensor.Color.Verify
import StressTensor.Comparator
import StressTensor.Cone.Verify
import StressTensor.Conservation.Inversion.Audit
import StressTensor.Conservation.Isolate.Verify
import StressTensor.Conservation.Verify
import StressTensor.Contact.Audit
import StressTensor.Detect.Verify
import StressTensor.Experiment.Perturb.Verify
import StressTensor.Experiment.Scale.Verify
import StressTensor.Experiment.Sum.Verify
import StressTensor.Kernel.Verify
import StressTensor.KernelGerm.Verify
import StressTensor.KernelScale.Verify
import StressTensor.Local.Activate.Verify
import StressTensor.Local.Audit
import StressTensor.Local.Embedding.Verify
import StressTensor.Local.Fourier.Audit
import StressTensor.Local.Grid.Verify
import StressTensor.Local.Remote.Verify
import StressTensor.Local.Rotated.Audit
import StressTensor.Local.RotatedMode.Audit
import StressTensor.Local.RotatedSensor.Verify
import StressTensor.Local.RotatedWindow.Audit
import StressTensor.Local.Screen.Audit
import StressTensor.Local.Support.Verify
import StressTensor.Lower.Verify
import StressTensor.Measurement.Triple.Verify
import StressTensor.Mirror.Verify
import StressTensor.Native.Rational.Limit.Verify
import StressTensor.Native.Rational.Verify
import StressTensor.Native.Verify
import StressTensor.Orbit.Verify
import StressTensor.ParityBridge.Verify
import StressTensor.ParityBridge.WindowVerify
import StressTensor.Pointwise.Lattice.Nearest
import StressTensor.Pointwise.Verify
import StressTensor.Primary.Audit
import StressTensor.Primary.Cocycle.Audit
import StressTensor.Primary.Frame.Audit
import StressTensor.Primary.Rotation.Audit
import StressTensor.PrimaryShift.Verify
import StressTensor.Probe.Coarse.Verify
import StressTensor.Probe.Detection.Verify
import StressTensor.Probe.Raw.Verify
import StressTensor.Probe.Verify
import StressTensor.RadialAnalytic.Verify
import StressTensor.Reflection.Verify
import StressTensor.Route.Geometry.Verify
import StressTensor.Route.Polynomial.Verify
import StressTensor.Route.Verify
import StressTensor.Separation.Verify
import StressTensor.Shear.Detect.Verify
import StressTensor.Shear.Matrix.Verify
import StressTensor.Shear.Verify
import StressTensor.Sign.Audit
import StressTensor.Spin.Shift.Verify
import StressTensor.ThreePoint.Audit
import StressTensor.TwoPoint.Verify
import StressTensor.Unit.Ratio.Verify
import StressTensor.Unit.Verify
import StressTensor.Unitarity.Finite.Verify
import StressTensor.Unitarity.Turn.Verify
import StressTensor.Unitarity.Verify
import StressTensor.Ward.Quadratic.Verify
import StressTensor.Ward.Remainder.Verify
import StressTensor.Ward.Verify
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean

set_option maxHeartbeats 240000000 in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut localModules := 0
  for modName in modules, data in env.header.moduleData do
    let parts := modName.toString.splitOn "."
    if parts.contains "Challenge" || parts.contains "Reference" then
      throwError "Forbidden import {modName}"
    unless modName.getRoot == `StressTensor do continue
    localModules := localModules + 1
    for n in data.constNames do
      if let some info := env.find? n then
        if info.isAxiom then throwError "New axiom {n} in {modName}"
        if info.isTheorem then
          count := count + 1
          for ax in (← collectAxioms n) do
            unless allowed.contains ax do throwError "Unexpected axiom {ax} in {n}"
  IO.println s!"Checked {count} visible theorem declarations across {localModules} private modules."
  IO.println s!"Allowed axioms {allowed}. No challenge or reference imports."
