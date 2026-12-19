module

public import StressTensor.IsingIII.WardCharge.Endpoint
import StressTensor.IsingIII.WardCharge.PairDerivative
import StressTensor.IsingIII.WardCharge.Polarization

/-! A stress inside the cutoff is recovered from a pair of magnetic
points inside it. Differentiate the exact pair at each positive radius.
The cubic weight then follows from the two limits of values. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open DilationCharge MagneticPair

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}
    {m : ℕ} {χ : RealTest} {p e : Point 2} {y : Config 2 m} {r c : ℝ}

private theorem motion_ends (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (h₁ : (χ : Point 2 → ℝ) =ᶠ[𝓝 (p + (r / 2) • e)] fun _ => 1)
    (h₂ : (χ : Point 2 → ℝ) =ᶠ[𝓝 (p - (r / 2) • e)] fun _ => 1)
    (hy : ∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 0) :
    motion (velocity χ p hc) (ends y p e r) =
      Fin.cons ((r / 2) • e) (Fin.cons (-((r / 2) • e)) (0 : Config 2 m)) := by
  funext i j
  cases i using Fin.cases with
  | zero =>
    simp only [motion, ends, Fin.cons_zero, velocity_apply, h₁.eq_of_nhds, Pi.add_apply,
      add_sub_cancel_left, mul_one]
  | succ i =>
    cases i using Fin.cases with
    | zero =>
      simp only [motion, ends, Fin.cons_succ, Fin.cons_zero, velocity_apply, h₂.eq_of_nhds,
        Pi.sub_apply, Pi.neg_apply, mul_one]
      ring
    | succ i =>
      simp only [motion, ends, Fin.cons_succ, velocity_apply, (hy i).eq_of_nhds, mul_zero,
        Pi.zero_apply]

private theorem divergence_ends (hc : HasCompactSupport (χ : Point 2 → ℝ))
    (h₁ : (χ : Point 2 → ℝ) =ᶠ[𝓝 (p + (r / 2) • e)] fun _ => 1)
    (h₂ : (χ : Point 2 → ℝ) =ᶠ[𝓝 (p - (r / 2) • e)] fun _ => 1)
    (hy : ∀ j, (χ : Point 2 → ℝ) =ᶠ[𝓝 (y j)] fun _ => 0) :
    (∑ i, divergence (velocity χ p hc) (ends y p e r i)) = 6 := by
  simp only [ends, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, divergence_local hc p h₁,
    divergence_local hc p h₂, fun j => divergence_local hc p (hy j), mul_zero,
    Finset.sum_const_zero]
  norm_num

/-- At full separation r the Ward response is r times the derivative
of the normalized pair. All other magnetic positions stay fixed. -/
theorem enclosed_derivative (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated (Fin.cons p (Fin.elim0 : Config 2 0)) y)
    (hχ : IsCutoff (k := 0) χ p Fin.elim0 y) (he : radius e = 1) :
    ∀ᶠ r : ℝ in 𝓝[>] 0,
      HasDerivAt (normalizedPair (k := 0) Δ T.kernel Fin.elim0 y Fin.elim0 p e)
        (chargePair (k := 0) Δ T.kernel Fin.elim0 y Fin.elim0 χ p p e r / r) r := by
  filter_upwards [self_mem_nhdsWithin, separated_ends hs he, near_ends hχ.2.1 e]
    with r hr hsep hg
  have hi := (separated_iff.mp hsep).2.1
  have hw := separated_window hsep (constantNear_zero hχ.2.2.1)
    (((constantNear_zero hχ.2.2.2).cons hg.2).cons hg.1) p
  have hder := hasDerivAt_pair (Δ := Δ) hr
    ((magnetic_smooth hT.magnetic hi).differentiableAt (by simp))
    (motion_ends hχ.1 hg.1 hg.2 hχ.2.2.2) (divergence_ends hχ.1 hg.1 hg.2 hχ.2.2.2)
  refine hder.congr_deriv ?_
  rw [chargePair, charge_action hT hχ.1 hi hw, div_mul_eq_mul_div]

/-- Enclosing one stress with only magnetic spectators. The comparison
uses the same cubic difference at the level of the mixed kernel and of
the integrated charge. No derivative of a limiting error occurs. -/
theorem enclosed_stress (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hU : UniformFusion Δ T.kernel c) (hc : c ≠ 0)
    (p : Point 2) (y : Config 2 m)
    (hs : IsSeparated (Fin.cons p (Fin.elim0 : Config 2 0)) y)
    (χ : RealTest) (hχ : IsCutoff (k := 0) χ p Fin.elim0 y) (B : Tensor) :
    charge T.kernel (Fin.cons p (Fin.elim0 : Config 2 0)) y (Fin.cons B Fin.elim0) χ p =
      3 * T.kernel 1 m (Fin.cons p Fin.elim0) y (Fin.cons B Fin.elim0) := by
  have hx := (constantNear_zero hχ.2.2.1).cons hχ.2.1
  have hy := constantNear_zero hχ.2.2.2
  have hw := separated_window hs hx hy p
  refine integral_of_shear hs hT.symmetricTraceless hw
    (fun _ => integrand_integrable hT.smooth hχ.1 hw _) ?_ B
  intro e f he hf
  have hwgt := weight_of_pair (tendsto_pair hU hs Fin.elim0 he hf)
    (pair_charge_limit hT hU hs hχ.1 hx hy p Fin.elim0 he hf)
    (enclosed_derivative hT hs hχ he) (enclosed_derivative hT hs hχ hf)
  exact mul_left_cancel₀ hc (hwgt.trans (mul_left_comm _ _ _))

end StressTensor.IsingIII.WardCharge
end
