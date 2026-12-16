module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaging the cost of many reports

For an exponent between zero and one, Jensen's inequality uses only
the number of reports and their total mass. A separate scalar identity
records the resulting power of the scale ratio.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

/-- Sum of a concave power with an upper bound on the number of terms
and an upper bound on their sum. Empty families are allowed. -/
theorem sum_rpow_le_count {ι : Type*} (I : Finset ι) (F : ι → ℝ)
    {η N B : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hF : ∀ i ∈ I, 0 ≤ F i)
    (hN : (I.card : ℝ) ≤ N) (hB : ∑ i ∈ I, F i ≤ B) :
    ∑ i ∈ I, F i ^ η ≤ N ^ (1 - η) * B ^ η := by
  have hs := Finset.sum_nonneg hF
  have hb := hs.trans hB
  have hn := (Nat.cast_nonneg (α := ℝ) I.card).trans hN
  rcases I.eq_empty_or_nonempty with he | hi
  · rw [he, Finset.sum_empty]
    exact mul_nonneg (Real.rpow_nonneg hn _) (Real.rpow_nonneg hb _)
  let n := (I.card : ℝ)
  have hp : 0 < n := Nat.cast_pos.mpr (Finset.card_pos.mpr hi)
  have hw : ∑ _i ∈ I, n⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ hp.ne'
  have hj := (Real.concaveOn_rpow hη hη').le_map_sum
    (p := F) (fun _ _ => (inv_pos.mpr hp).le) hw (fun i hi => hF i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  calc
    _ ≤ n * (n⁻¹ * ∑ i ∈ I, F i) ^ η := (inv_mul_le_iff₀ hp).mp hj
    _ = n ^ (1 - η) * (∑ i ∈ I, F i) ^ η := by
      rw [Real.mul_rpow (inv_pos.mpr hp).le hs, Real.inv_rpow hp.le, Real.rpow_sub hp,
        Real.rpow_one, div_eq_mul_inv, mul_assoc]
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow hp.le hN (sub_nonneg.mpr hη'))
      (Real.rpow_le_rpow hs hB hη) (Real.rpow_nonneg hs _) (Real.rpow_nonneg hn _)

/-- Dividing by the number of surfaces after the two applications of
the patch bound and the bulk estimate leaves the displayed exponent. -/
theorem report_power_bound {K κ N A B M α η : ℝ}
    (hK : 0 < K) (hκ : 0 < κ) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (h : κ * K * M ≤ A * K ^ (-α) * ((N * K ^ 3) ^ (1 - η) * (B * K ^ (3 / 2 : ℝ)) ^ η)) :
    M ≤ (A / κ * N ^ (1 - η) * B ^ η) * K ^ (1 / 2 - α + 3 * (1 - η) / 2) := by
  apply le_of_mul_le_mul_left _ (mul_pos hκ hK)
  refine h.trans_eq ?_
  have he : 1 / 2 - α + 3 * (1 - η) / 2 =
      -α + (3 : ℝ) * (1 - η) + (3 / 2) * η - 1 := by ring
  rw [he, Real.rpow_sub hK, Real.rpow_add hK, Real.rpow_add hK, Real.rpow_one,
    Real.mul_rpow hN (pow_nonneg hK.le _), Real.mul_rpow hB (Real.rpow_nonneg hK.le _),
    ← Real.rpow_mul hK.le, ← Real.rpow_natCast_mul hK.le]
  push_cast
  field_simp

/-- The available power is strictly negative as soon as the loss from
the concave exponent fits into the decay beyond one half. -/
theorem report_exponent_neg {α η : ℝ} (h : 3 * (1 - η) / 2 < α - 1 / 2) :
    1 / 2 - α + 3 * (1 - η) / 2 < 0 := by
  linarith only [h]

end UniqueCFT.Mixing
end
