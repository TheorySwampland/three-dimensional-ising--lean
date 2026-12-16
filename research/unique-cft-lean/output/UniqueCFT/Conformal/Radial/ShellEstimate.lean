module

public import UniqueCFT.Conformal.Radial.CoordinateLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform polynomial remainder at a large enclosing sphere. The
same bound remains valid for individual terms lying beyond the sphere,
which permits summation over arbitrarily localized tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open CompactBound

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {Δ : ℝ} (hcf : IsConformalField μ Δ)
    {N : ℕ} {s : Finset ℝ} {x : Ambient μ} {r R : ℝ}

private theorem ratio (hr : 0 < r) (hR : 0 < R) (d : ℝ) :
    exp (-(log R-log r)*d) = (r/R)^d := by
  rw [Real.rpow_def_of_pos (div_pos hr hR),Real.log_div hr.ne' hR.ne',neg_sub]

include hμ in
private theorem small_item
    (hs' : ∀ d, d ∈ s ↔ d ∈ exponents (S hcf.1 1) N)
    (hr : 0 < r) (hb : r ≤ R) (hx : x ∈ localSpace μ (inside r)) :
    ‖shell hcf.1 R x - ∑ d ∈ s, (R^d)⁻¹ • coordinate hcf.1 d r x‖ ≤
      (1+s.card : ℝ) * (r/R)^N * ‖x‖ := by
  have hR := hr.trans_le hb
  have hp := sub_nonneg.mpr (Real.log_le_log hr hb)
  obtain ⟨g,hg,hu⟩ := gap (finite_levels hμ hcf) N
  have he := remainder (S_compact hμ hcf.1 one_pos)
    (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp (S_selfAdjoint hμ hcf 1))
    (fun _ _ h h' => eigen_bounds hμ hcf h h') hp
    (A := S hcf.1 (log R-log r)) (fun _ _ h => mode_of_one hμ hcf h _ hp)
    hs' hu (shell hcf.1 r x)
  have hz : ∀ d ∈ s, (R^d)⁻¹ • coordinate hcf.1 d r x =
      exp (-(log R-log r)*d) • proj (S hcf.1 1) d (shell hcf.1 r x) := by
    intro d _
    rw [coordinate_apply,smul_smul,ratio hr hR,Real.div_rpow hr.le hR.le,
      div_eq_mul_inv,mul_comm]
    rfl
  rw [shell_grow hμ hcf hr hb hx,Finset.sum_congr rfl hz]
  rw [ratio hr hR] at he
  refine he.trans (mul_le_mul ?_ (shell_le _ _ _) (norm_nonneg _) (by positivity))
  have h : (r/R)^((N : ℝ)+g) ≤ (r/R)^N := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) ((div_le_one hR).mpr hb)
      (le_add_of_nonneg_right hg.le)
  exact h.trans (le_mul_of_one_le_left (by positivity) (le_add_of_nonneg_right (by positivity)))

private theorem large_item (hs : ∀ d ∈ s, 0 ≤ d ∧ d ≤ (N:ℝ))
    (hr : 0 < r) (hR : 0 < R) (hb : R ≤ r) (x : Ambient μ) :
    ‖shell hcf.1 R x - ∑ d ∈ s, (R^d)⁻¹ • coordinate hcf.1 d r x‖ ≤
      (1+s.card : ℝ) * (r/R)^N * ‖x‖ := by
  have hq : 1 ≤ r/R := (one_le_div hR).mpr hb
  have h₁ : ‖shell hcf.1 R x‖ ≤ (r/R)^N * ‖x‖ :=
    (shell_le _ _ _).trans (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hq))
  have h₂ : ∀ d ∈ s, ‖(R^d)⁻¹ • coordinate hcf.1 d r x‖ ≤ (r/R)^N * ‖x‖ := by
    intro d hd
    have hp := Real.rpow_pos_of_pos hR d
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp)]
    refine (mul_le_mul_of_nonneg_left (coordinate_le hcf.1 d hr x) (inv_pos.mpr hp).le).trans ?_
    rw [← mul_assoc,inv_mul_eq_div,← Real.div_rpow hr.le hR.le,← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hq (hs d hd).2) (norm_nonneg _)
  refine (norm_sub_le _ _).trans (le_trans (add_le_add h₁ (norm_sum_le_of_le s h₂)) ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  exact le_of_eq (by ring)

include hμ in
theorem shell_estimate (N : ℕ) :
    ∃ s : Finset ℝ, (∀ d ∈ s, 0 ≤ d ∧ d ≤ (N:ℝ)) ∧
    ∀ R r : ℝ, 0 < R → 0 < r → ∀ x ∈ localSpace μ (inside r),
      ‖shell hcf.1 R x - ∑ d ∈ s, (R^d)⁻¹ • coordinate hcf.1 d r x‖ ≤
        ((1+s.card : ℝ)*(R^N)⁻¹) * (r^N * ‖x‖) := by
  let hf := finite_levels hμ hcf N
  have hs (d : ℝ) (hd : d ∈ hf.toFinset) : 0 ≤ d ∧ d ≤ (N:ℝ) := by
    have he := hf.mem_toFinset.mp hd
    exact ⟨he.1,he.2.1⟩
  refine ⟨hf.toFinset,hs,fun R r hR hr x hx => ?_⟩
  rw [show ((1+hf.toFinset.card : ℝ)*(R^N)⁻¹) * (r^N * ‖x‖) =
    (1+hf.toFinset.card : ℝ)*(r/R)^N*‖x‖ by rw [div_pow,div_eq_mul_inv]; ring]
  rcases le_total r R with h|h
  · exact small_item hμ hcf (fun _ => hf.mem_toFinset) hr h hx
  · exact large_item hcf hs hr hR h x

end UniqueCFT.Radial
end
