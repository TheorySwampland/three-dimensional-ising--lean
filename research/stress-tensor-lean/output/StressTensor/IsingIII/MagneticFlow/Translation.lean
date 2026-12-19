module

public import StressTensor.IsingIII.MagneticFlow.Local
public import StressTensor.IsingIII.MagneticFlow.Word
public import UniqueCFT.Conformal.Radial.LineGeometry
import Mathlib.Tactic.FinCases

/-! # The three physical translation groups -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.MagneticFlow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.WardCharge.Observable.Local (LocalOrbits)
open StressTensor.IsingIII.FieldIdentity (LocalWord)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open scoped ContDiff
variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {k : Fin 10}

/-- Translation by an arbitrary spacetime vector on the original
magnetic representation. -/
theorem translation_orbits (R : WightmanFamily 2) (v : Point 2)
    (O : Set (Point 2)) (ho : IsOpen O) (hn : O.Nonempty) :
    LocalOrbits (GNS.timeGroup R v) O := by
  apply local_orbits _ (fun t => GNS.shift (t • v)) (fun t x => x - t • v) (fun _ => 1)
    (GNS.timeGroup_vector R v) _ _ _ _ O ho hn
  · intro t f x
    rw [GNS.shift_apply, one_mul]
  · simp
  · intro t x
    rw [neg_smul, sub_neg_eq_add, sub_add_cancel]
  · fun_prop

/-- In each translation slot the vacuum derivative vanishes and the
test derivative is the negative directional derivative. -/
theorem translation (R : WightmanFamily 2) (Δ : ℝ) (i : Fin 3) :
    Acts R Δ (i.castAdd 7) (GNS.timeGroup R (Radial.axis i)) := by
  refine ⟨GNS.timeGroup_vacuum _ _, ?_, translation_orbits R _⟩
  intro n f _
  refine ⟨fun j => GNS.testDerivative (Radial.axis i) (f j), ?_,
    GNS.hasDerivAt_vector_zero _ _ _⟩
  intro j x
  have h₀ : Ward.weight (i.castAdd 7) x = 0 := by fin_cases i <;> rfl
  have hv : Ward.velocity (i.castAdd 7) x = Radial.axis i := by
    funext k
    fin_cases i <;> fin_cases k <;> simp [Ward.velocity, Radial.axis]
  rw [GNS.testDerivative_apply, h₀, hv, mul_zero, zero_mul, zero_sub]

end StressTensor.IsingIII.MagneticFlow
