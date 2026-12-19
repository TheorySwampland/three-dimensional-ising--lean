module

public import StressTensor.IsingIII.MagneticFlow.Flow
public import UniqueCFT.Conformal.Diamond.ScaleGroup

/-! # Magnetic dilation on the actual GNS space -/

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

open UniqueCFT.Diamond (scaleGroup scaleFlow scaleGroup_vector scaleTest_apply scaleTest_tendsto)

/-- Parameter is log length. The pushforward of spacetime density
contributes the factor with exponent Δ minus three. -/
theorem dilation (hR : IsWightmanReconstruction μ R) (hs : IsScaleCovariant μ Δ) :
    Acts R Δ 6 (scaleGroup hR hs) := by
  refine acts_of_flow (scaleFlow hR hs) (a := fun t => Real.exp (t * (Δ-3)))
    (L := fun t x => Real.exp (-t) • x) (scaleTest_apply Δ) (by simp)
    (by fun_prop) (by fun_prop) (by simp) ?_ ?_ (scaleTest_tendsto Δ)
    _ (scaleGroup_vector hR hs) ?_
  · intro x
    change HasDerivAt _ ((Δ-3)*1) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Δ-3)).exp
  · intro x
    change HasDerivAt _ (-x) 0
    simpa using ((hasDerivAt_id' (0 : ℝ)).neg.exp.smul_const x)
  intro t x
  rw [neg_neg, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

end StressTensor.IsingIII.MagneticFlow
