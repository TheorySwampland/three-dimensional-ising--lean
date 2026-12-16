module

public import UniqueCFT.Observation.SignalGlobal
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Volume control for one color of disjoint blocks. Summing the squared
block sizes costs just the largest block times the total site count. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Signal.Coloring

open scoped Finset

variable {I C B : Type*} [Fintype I] [Fintype C] [Fintype B] (P : Coloring I C B)

theorem sum_card_le (c : C) :
    ∑ b, (#(P.sites c b) : ℝ) ≤ Fintype.card I := by
  have h := P.sum_sites (fun _ => 1)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  exact (Finset.single_le_sum
    (f := fun c => ∑ b, (#(P.sites c b) : ℝ))
    (fun _ _ => Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ c)).trans_eq h

theorem cost_le_volume (c : C) {V m : ℝ} (hV : (Fintype.card I : ℝ) ≤ V)
    (hm : 0 ≤ m) (hs : ∀ b, (#(P.sites c b) : ℝ) ≤ m) (u : ℝ) :
    (∑ b, ((#(P.sites c b) : ℝ) * u) ^ 2) ≤ m * V * u ^ 2 := by
  calc
    _ ≤ ∑ b, m * (#(P.sites c b) : ℝ) * u ^ 2 := by
      refine Finset.sum_le_sum fun b _ => ?_
      rw [mul_pow, sq (#(P.sites c b) : ℝ)]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hs b) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = m * (∑ b, (#(P.sites c b) : ℝ)) * u ^ 2 := by rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((P.sum_card_le c).trans hV) hm) (sq_nonneg _)

/-- The spatial exponent is `3 / 2 - 2 * γ`: volume contributes its
square root and the conditional spin bounds enter once per replica. -/
theorem cost_le_scale (c : C) {V L x d r M γ : ℝ}
    (hV : (Fintype.card I : ℝ) ≤ V) (hL : 0 ≤ L) (hx : 0 < x) (hd : 0 ≤ d)
    (hs : ∀ b, (#(P.sites c b) : ℝ) ≤ V * L ^ 2 * x ^ 3)
    (hsize : V * d * r ^ 2 ≤ M * x ^ (-(2 * γ))) :
    (∑ b, ((#(P.sites c b) : ℝ) * (d * (2 * r ^ 2))) ^ 2) ≤
      (2 * L * M * x ^ (3 / 2 - 2 * γ)) ^ 2 := by
  have hV₀ : 0 ≤ V := (Nat.cast_nonneg _).trans hV
  refine (P.cost_le_volume c hV (by positivity : 0 ≤ V * L ^ 2 * x ^ 3) hs _).trans ?_
  have he : (x ^ (3 / 2 : ℝ)) ^ 2 = x ^ 3 := by
    rw [← Real.rpow_mul_natCast hx.le]
    norm_num
  calc
    _ = (2 * L * x ^ (3 / 2 : ℝ) * (V * d * r ^ 2)) ^ 2 := by
      rw [mul_pow (2 * L * x ^ (3 / 2 : ℝ)), mul_pow (2 * L), he]
      ring
    _ ≤ (2 * L * x ^ (3 / 2 : ℝ) * (M * x ^ (-(2 * γ)))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hsize (by positivity)) _
    _ = _ := by
      rw [sub_eq_add_neg, Real.rpow_add hx]
      ring

end UniqueCFT.Observation.Signal.Coloring
end
