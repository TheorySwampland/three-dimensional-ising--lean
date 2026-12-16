module

public import UniqueCFT.Analysis.Rigidity.Profile.Radial
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Recovering the unscaled lattice coefficients to arbitrary order.
The scale zero node gives the exact integer position as its argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

variable {ι V W : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {b : ℕ} {C : V ≃L[ℝ] V} {f : Grid ι → V}

theorem Scheme.integer_error (h : Scheme b (radial ι) C f) (q : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Grid ι, 1 ≤ ‖realPoint z‖ →
      ‖f z - kernel b C f (realPoint z)‖ ≤ K*‖realPoint z‖^(-q) := by
  let D := ‖C.symm.toContinuousLinearMap‖
  have hd : 0 ≤ D := norm_nonneg _
  obtain ⟨Q,hQ⟩ := h.change
  obtain ⟨p₀,hp₀⟩ := order_exists h.base (by norm_num : (0:ℝ) < 1/2) D Q
  let N := ⌈q⌉₊
  let p := max p₀ (Q+N)
  have hp : D*(b:ℝ)^Q/(b:ℝ)^p ≤ 1/2 :=
    (div_le_div_of_nonneg_left (by positivity) (pow_pos (base_pos h.base) _)
      (pow_le_pow_right₀ (base_one h.base).le (le_max_left _ _))).trans hp₀
  obtain ⟨K,hK,hc⟩ := hQ p
  refine ⟨2*(D*K*2^Q),by positivity,fun z hz => ?_⟩
  have hl := zero_lt_one.trans_le hz
  have he : extent z ≤ 2*‖realPoint z‖ := by unfold extent; linarith
  have hu := h.reverse (z := z) hz hK hc hp 0
  rw [normalized,pow_zero,one_apply_eq_self,dist_eq_norm,
    show site b 0 z = realPoint z by ext; simp [site,realPoint],Nat.zero_add,pow_one] at hu
  change _ ≤ 2*(D*K*extent z^Q/‖realPoint z‖^p) at hu
  refine hu.trans ?_
  have hm : ‖realPoint z‖^(Q+N) ≤ ‖realPoint z‖^p :=
    pow_le_pow_right₀ hz (le_max_right _ _)
  have ht : D*K*extent z^Q ≤ D*K*(2*‖realPoint z‖)^Q :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (extent_pos z).le he _) (by positivity)
  refine (mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) ht (by positivity) hm) zero_le_two).trans ?_
  rw [mul_pow,pow_add]
  have hv : ‖realPoint z‖^(-(N:ℝ)) ≤ ‖realPoint z‖^(-q) :=
    Real.rpow_le_rpow_of_exponent_le hz (neg_le_neg (Nat.le_ceil q))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by positivity))
  rw [Real.rpow_neg hl.le,Real.rpow_natCast,← div_eq_mul_inv]
  apply le_of_eq
  rw [← mul_div_assoc,div_eq_div_iff (by positivity) (by positivity)]
  ring

theorem Scheme.integer_read_error (h : Scheme b (radial ι) C f) (q : ℝ) (P : V →L[ℝ] W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Grid ι, 1 ≤ ‖realPoint z‖ →
      ‖P (f z) - P (kernel b C f (realPoint z))‖ ≤ K*‖realPoint z‖^(-q) := by
  obtain ⟨K,hK,he⟩ := h.integer_error q
  refine ⟨‖P‖*K,by positivity,fun z hz => ?_⟩
  rw [← map_sub,mul_assoc]
  exact (P.le_opNorm _).trans (mul_le_mul_of_nonneg_left (he z hz) (norm_nonneg _))

theorem Scheme.integer_decay (h : Scheme b (radial ι) C f) {q : ℝ} (hq : 0 ≤ q)
    (ht : ∃ D : ℝ, 0 ≤ D ∧ ∀ n : ℕ, ‖C.toContinuousLinearMap^n‖*((b:ℝ)^n)^q ≤ D)
    (P : V →L[ℝ] W) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Grid ι, 1 ≤ ‖realPoint z‖ →
      ‖P (f z)‖ ≤ K*‖realPoint z‖^(-q) := by
  obtain ⟨K,hK,hk⟩ := h.integer_read_error q P
  obtain ⟨M,hM,hm⟩ := h.read_decay hq ht P
  refine ⟨K+M,by positivity,fun z hz => ?_⟩
  rw [add_mul]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (hk z hz) (hm _ hz).1)

end UniqueCFT.Rigidity.Profile
end
