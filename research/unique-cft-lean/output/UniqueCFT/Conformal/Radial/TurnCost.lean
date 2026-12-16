module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Numerical estimates for a pair of equal small displacements. They
are uniform in the exponent up to three. The cost constants are chosen
so that four short turns fit strictly below the orthogonality bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.TurnCost

open scoped RealInnerProductSpace

variable {d t : ℝ}

theorem diagonal (hd : d ≤ 3) (ht : 0 < t) (hs : t ≤ 1/100) :
    ((1-t)^2)^(-d) - 1 ≤ 13/2*t := by
  have hp : 0 < 1-t := by linarith
  have hu := Real.rpow_le_rpow_of_exponent_ge (sq_pos_of_pos hp)
    (pow_le_one₀ hp.le (by linarith)) (neg_le_neg hd)
  rw [Real.rpow_neg (sq_nonneg _) 3,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← pow_mul] at hu
  have hb : 1-6*t ≤ (1-t)^6 := by
    simpa only [Nat.cast_ofNat,mul_neg,← sub_eq_add_neg] using
      one_add_mul_le_pow (by linarith : -2 ≤ -t) 6
  refine (sub_le_sub hu le_rfl).trans ?_
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left hb (show 0 ≤ 13/2*t+1 by positivity)
  nlinarith only [he,ht,mul_le_mul_of_nonneg_left hs ht.le]

theorem transverse (hd : d ≤ 3) (ht : 0 < t) (hs : t ≤ 1/100) :
    9/10 ≤ (1+t^2)^(-d) := by
  have hp : 1 ≤ 1+t^2 := le_add_of_nonneg_right (sq_nonneg _)
  refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hp (neg_le_neg hd))
  rw [Real.rpow_neg (by positivity),show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast,
    ← one_div,le_div_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ 1+t^2)
    (by nlinarith only [ht,hs] : 1+t^2 ≤ 101/100) 3
  linarith only [he]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem cauchy (ht : 0 < t) (u v x y : H)
    (hu : ‖x‖^2 ≤ 13/2*t*‖u‖^2) (hv : ‖y‖^2 ≤ 13/2*t*‖v‖^2) :
    ⟪x,y⟫ ≤ 13/2*t*(‖u‖*‖v‖) := by
  refine (real_inner_le_norm _ _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow]
  refine (mul_le_mul hu hv (sq_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem displacement (T : H →ₗᵢ[ℝ] H) (v : H) {b : ℝ} (ht : 0 < t) (hb : 9/10 ≤ b)
    (h : b * ⟪T v-v,T v⟫ - ⟪T v-v,v⟫ ≤ 13/2*t*(‖T v-v‖*‖v‖)) :
    ‖T v-v‖ ≤ 7*t*‖v‖ := by
  have hv : ⟪T v-v,T v⟫ = ‖T v-v‖^2/2 := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,T.norm_map,real_inner_comm]
    ring
  have hw : ⟪T v-v,v⟫ = -(‖T v-v‖^2/2) := by
    rw [inner_sub_left,real_inner_self_eq_norm_sq,norm_sub_sq_real,T.norm_map]
    ring
  rw [hv,hw] at h
  rcases (norm_nonneg (T v-v)).eq_or_lt with hz|hp
  · rw [← hz]
    positivity
  apply le_of_mul_le_mul_right _ hp
  have ha := mul_le_mul_of_nonneg_right hb (sq_nonneg ‖T v-v‖)
  linarith only [ha,h,show 0 ≤ t*‖v‖*‖T v-v‖ by positivity]

end UniqueCFT.Radial.TurnCost
end
