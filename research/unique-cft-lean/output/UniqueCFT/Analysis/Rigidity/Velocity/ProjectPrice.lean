module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectTower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The outer scale pays for one extra step. The remaining charges
are bounded by a small multiple of the logarithmic depth already
reached at the test scale. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

theorem price (N : ℕ) {δ q ε : ℝ} (_hd : 0 ≤ δ) (hq : q ∈ Ioo (0:ℝ) 1)
    (he : 0 < ε) :
    ∃ R₀ > (0:ℝ), ∀ R ∈ Ioc (0:ℝ) R₀, ∀ t ∈ Ioc (0:ℝ) R, ∀ i : ℕ,
      t ≤ q^i * R → ∀ j ≤ i+1, -ε * (-Real.log t) ≤ lowerAt N q R δ j := by
  let L := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq.1 hq.2)
  let A := 8*(N:ℝ)*δ^2
  have hA : 0 ≤ A := by unfold A; positivity
  let K := L + A/(ε*L)
  refine ⟨Real.exp (-K),Real.exp_pos _,?_⟩
  intro R hR t ht i hi j hj
  have hr : K ≤ -Real.log R := by
    have hh := Real.log_le_log hR.1 hR.2
    rw [Real.log_exp] at hh
    linarith only [hh]
  have h₁ : L ≤ -Real.log R :=
    (le_add_of_nonneg_right (div_nonneg hA (mul_pos he hL).le)).trans hr
  have h₂ : A/(ε*L) ≤ -Real.log R :=
    (le_add_of_nonneg_left hL.le).trans hr
  have bound (k : ℕ) : charge N (slopeAt q R (k+1)) δ ≤ ε*L := by
    have hk : -Real.log R ≤ slopeAt q R (k+1) := by
      rw [slopeAt,Nat.add_sub_cancel]
      exact neg_le_neg (Real.log_le_log (mul_pos (pow_pos hq.1 _) hR.1)
        (mul_le_of_le_one_left hR.1.le (pow_le_one₀ hq.1.le hq.2.le)))
    exact (div_le_iff₀ (hL.trans_le (h₁.trans hk))).mpr
      ((div_le_iff₀' (mul_pos he hL)).mp (h₂.trans hk))
  have hj' : (j:ℝ)*L ≤ -Real.log t := by
    have hu := Real.log_le_log ht.1 hi
    rw [Real.log_mul (pow_ne_zero i hq.1.ne') hR.1.ne',Real.log_pow] at hu
    have hj₀ : (j:ℝ) ≤ (i:ℝ)+1 := by exact_mod_cast hj
    have hj₁ := mul_le_mul_of_nonneg_right hj₀ hL.le
    unfold L at hj₁ h₁ ⊢
    linarith only [hj₁,h₁,hu]
  have hs := Finset.sum_le_sum (s := Finset.range j) fun k _ => bound k
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  unfold lowerAt
  linarith only [hs,mul_le_mul_of_nonneg_left hj' he.le]

end UniqueCFT.Rigidity.Velocity.Pass
end
