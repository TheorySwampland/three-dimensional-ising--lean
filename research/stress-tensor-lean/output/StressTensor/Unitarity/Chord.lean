module

public import StressTensor.Unitarity.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A sharp lower bound for the speed of a rotation orbit that
joins antipodal vectors. Repeated bisection compares its chords with
those of a great semicircle. Only the derivative at zero is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Unitarity

open Filter Real UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

private theorem bisect {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →ₗᵢ[ℝ] E) (u : E) {θ : ℝ} (hc : 0 ≤ cos θ)
    (h : ⟪T (T u), u⟫ ≤ cos (2 * θ) * ‖u‖^2) :
    ⟪T u, u⟫ ≤ cos θ * ‖u‖^2 := by
  have hs : ‖T (T u) + u‖ ≤ 2 * cos θ * ‖u‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [norm_add_sq_real, T.norm_map, T.norm_map]
    rw [cos_two_mul] at h
    linarith only [h]
  have hm := (real_inner_le_norm (T (T u) + u) (T u)).trans
    (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  rw [inner_add_left, T.inner_map_map, real_inner_comm (T u) u, T.norm_map] at hm
  linarith only [hm]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    {u v : Space μ} {i j : Fin 3} {τ : ℝ}

private theorem dyadic_inner (hij : i ≠ j) (hf : turn hμ i j τ u = -u) (n : ℕ) :
    ⟪turn hμ i j (τ * (1/2)^n) u, u⟫ ≤ cos (π * (1/2)^n) * ‖u‖^2 := by
  induction n with
  | zero => simp [hf]
  | succ n ih =>
    apply bisect
    · apply cos_nonneg_of_neg_pi_div_two_le_of_le
      · exact le_trans (neg_nonpos.mpr (by positivity)) (by positivity)
      · rw [pow_succ, ← mul_assoc]
        have h := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (n := n)
        linarith only [mul_le_mul_of_nonneg_left h pi_pos.le]
    rw [← turn_add hμ hij, pow_succ,
      show τ * ((1/2)^n * (1/2)) + τ * ((1/2)^n * (1/2)) = τ * (1/2)^n by ring,
      show 2 * (π * ((1/2)^n * (1/2))) = π * (1/2)^n by ring]
    exact ih

theorem dyadic_chord (hij : i ≠ j) (hf : turn hμ i j τ u = -u) (n : ℕ) :
    2 * sin (π / 2 * (1/2)^n) * ‖u‖ ≤ ‖turn hμ i j (τ * (1/2)^n) u - u‖ := by
  have h := dyadic_inner hμ hij hf n
  rw [show π * (1/2)^n = 2 * (π / 2 * (1/2)^n) by ring, cos_two_mul_eq_one_sub] at h
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [norm_sub_sq_real, LinearIsometry.norm_map]
  linarith only [h]

/-- In time τ a curve on a real Hilbert sphere joining opposite vectors
by a one-parameter rotation requires speed at least π times the radius
divided by τ. No choice of a spectral decomposition is involved. -/
theorem antipodal_speed (hij : i ≠ j) (ht : 0 < τ) (hf : turn hμ i j τ u = -u)
    (hd : HasDerivAt (fun t => turn hμ i j t u) v 0) :
    π * ‖u‖ ≤ τ * ‖v‖ := by
  have hs : HasDerivAt (fun t : ℝ => 2 * sin (π / 2 * t) * ‖u‖) (π * ‖u‖) 0 := by
    convert ((((hasDerivAt_id' (0 : ℝ)).const_mul (π / 2)).sin).const_mul 2).mul_const ‖u‖ using 1
    rw [mul_zero, cos_zero]
    ring
  have hr : HasDerivAt (fun t => turn hμ i j (τ * t) u) (τ • v) 0 := by
    simpa only [Function.comp_def, mul_one] using
      hd.scomp_of_eq 0 ((hasDerivAt_id' (0 : ℝ)).const_mul τ) (mul_zero τ).symm
  have hg : Tendsto (fun n : ℕ => (1/2 : ℝ)^n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
        Eventually.of_forall fun n => pow_pos (by norm_num) n⟩
  have hd' := hr.tendsto_slope_zero_right.norm.comp hg
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hd'
  refine le_of_tendsto_of_tendsto (hs.tendsto_slope_zero_right.comp hg) hd' ?_
  refine Eventually.of_forall fun n => ?_
  simp only [Function.comp_apply, zero_add, mul_zero, sin_zero, zero_mul, sub_zero,
    turn_zero, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity :
      0 < ((1 / 2 : ℝ)^n)⁻¹)]
  exact mul_le_mul_of_nonneg_left (dyadic_chord hμ hij hf n) (by positivity)

/-- The radial action is parametrized by half the physical angle.
Antisymmetry under a quarter turn forces the physical generator to
have norm at least twice the norm of the vector. -/
theorem chord (hf : turn hμ 0 1 (π/4) u = -u)
    (hd : HasDerivAt (fun t => turn hμ 0 1 t u) ((2:ℝ) • v) 0) :
    2 * ‖u‖ ≤ ‖v‖ := by
  have h := antipodal_speed hμ (by decide : (0 : Fin 3) ≠ 1) (by positivity) hf hd
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  apply le_of_mul_le_mul_left _ pi_pos
  linarith only [h]

end StressTensor.Unitarity
end
