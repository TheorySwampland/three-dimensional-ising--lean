module

public import UniqueCFT.Conformal.Spectrum.Actual
import StressTensor.Shear.Fusion.Probe
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-! Reflection of the first configuration and concatenation preserve
product Lebesgue measure, including both zero-arity cases. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Magnetic

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped Topology InnerProductSpace

variable {n m : ℕ}

private theorem append_volume :
    MeasurePreserving (fun p : Config 2 n × Config 2 m => Fin.append p.1 p.2) := by
  have h := (volume_measurePreserving_piCongrLeft (fun _ : Fin (n + m) => Point 2)
    finSumFinEquiv).comp
    (volume_measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin n ⊕ Fin m => Point 2))
  convert h using 1
  funext p i
  simp only [Function.comp_apply, MeasurableEquiv.coe_piCongrLeft,
    MeasurableEquiv.coe_sumPiEquivProdPi_symm]
  cases i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, ← finSumFinEquiv_apply_left, Equiv.piCongrLeft_apply_apply]
    rfl
  | right j =>
    rw [Fin.append_right, ← finSumFinEquiv_apply_right, Equiv.piCongrLeft_apply_apply]
    rfl

theorem reflected_append_volume :
    MeasurePreserving (fun p : Config 2 n × Config 2 m =>
      Fin.append (fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (p.1 i)) p.2) := by
  have hθ : MeasurePreserving (QFTInfra.OsterwalderSchraderAxiom.timeReflection 2) := by
    rw [← funext Wick.timeMirror_apply]
    exact Shear.Fusion.rigid_volume Wick.timeMirror
  have hx : MeasurePreserving (fun x : Config 2 n => fun i => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2 (x i)) :=
    volume_preserving_pi (α' := fun _ : Fin n => Point 2) (β' := fun _ => Point 2)
      (f := fun _ => QFTInfra.OsterwalderSchraderAxiom.timeReflection 2) (fun _ => hθ)
  exact append_volume.comp (hx.prod (MeasurePreserving.id volume))

end StressTensor.IsingIII.OPE.Buffered.Magnetic
end
