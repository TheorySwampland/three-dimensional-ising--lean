module

public import StressTensor.Ward.Remainder.Main
import StressTensor.Affine.Locality.Main
import Mathlib.Tactic.Linarith

/-! Both Taylor channels on every sufficiently large physical box.
The common localization bound is supplied directly by the actual
critical-state observation theorem. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward.Remainder

open Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {W : WightmanFamily 2}
    {μ : FieldLaw} {m : ℕ} {f : Fin m → RealTest} {Δ R : ℝ} {v : Fin 3 → RealTest}

theorem quadratic_vanishes (h : IsMagneticCFTLimit ν z μ W Δ)
    (hf : IsCompactFamily f) (hR : 16 ≤ R) (hv : Quadratic.Supported R v) :
    Vanishes (grid ν z f R (fun a => Ward.quadratic a Δ v)) :=
  quadratic h (Affine.Locality.raw_local ν zero_lt_one zero_lt_one) hf hR hv

theorem remainder_vanishes (h : IsMagneticCFTLimit ν z μ W Δ)
    (hf : IsCompactFamily f) (hR : 16 ≤ R) (hv : Quadratic.Supported R v) :
    Vanishes (grid ν z f R (fun a => Ward.remainder a Δ v)) :=
  remainder h (Affine.Locality.raw_local ν zero_lt_one zero_lt_one) hf hR hv

theorem eventually_vanishes (h : IsMagneticCFTLimit ν z μ W Δ)
    (hf : IsCompactFamily f) (hv : IsCompactFamily v) :
    ∀ᶠ R : ℝ in atTop,
      Vanishes (grid ν z f R (fun a => Ward.quadratic a Δ v)) ∧
      Vanishes (grid ν z f R (fun a => Ward.remainder a Δ v)) := by
  have hc : IsCompact (⋃ i, tsupport (v i : Point 2 → ℝ)) := isCompact_iUnion hv
  obtain ⟨B,hB⟩ := hc.isBounded.exists_norm_le
  filter_upwards [eventually_ge_atTop (16:ℝ),eventually_ge_atTop (16*B)] with R hR hB'
  have hs : Quadratic.Supported R v :=
    fun i x hx => (hB x (Set.mem_iUnion.mpr ⟨i,hx⟩)).trans (by linarith)
  exact ⟨quadratic_vanishes h hf hR hs,remainder_vanishes h hf hR hs⟩

end StressTensor.Ward.Remainder
end
