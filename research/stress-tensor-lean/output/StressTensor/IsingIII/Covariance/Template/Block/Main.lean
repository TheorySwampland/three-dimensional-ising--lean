module

public import StressTensor.IsingIII.Covariance.Template.Block.Limit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A positive density of active blocks of any fixed radius gives
a volume lower bound on the second moment and a uniform interval bound. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Block

open QFTModel.Ising3D
open MeasureTheory Filter
open scoped Topology

/-- The number of changes and their likelihood upper bound depend
only on the radius, at the fixed critical temperature. -/
def constant (R : ℕ) : ℝ := Fintype.card (Move R) * (1 + ratioBound R criticalBeta)

theorem constant_pos (R : ℕ) : 0 < constant R := by
  have hp : 0 < ratioBound R criticalBeta :=
    zero_lt_one.trans_le (one_le_ratioBound R criticalBeta)
  unfold constant Move
  rw [Fintype.card_coe, Finset.card_powerset]
  positivity

private theorem interval_scale {a d D m B L P : ℝ} (ha : 0 < a) (hd : 0 < d)
    (hD : 0 < D) (hB : 0 < B) (hm : D / a ^ 3 ≤ m) (hL : 0 ≤ L)
    (hp : m * d ^ 2 * P ^ 2 ≤ B ^ 2 * (1 + L) ^ 2) :
    P ≤ B / (Real.sqrt D * d) * (1 + L) * a ^ (3 / 2 : ℝ) := by
  have he : (a ^ (3 / 2 : ℝ)) ^ 2 = a ^ 3 := by
    rw [← Real.rpow_mul_natCast ha.le]
    norm_num
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < D / a ^ 3 * d ^ 2 by positivity)
  calc
    _ ≤ m * d ^ 2 * P ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm (sq_nonneg _)) (sq_nonneg _)
    _ ≤ B ^ 2 * (1 + L) ^ 2 := hp
    _ = _ := by
      simp only [mul_pow, div_pow, he, Real.sq_sqrt hD.le]
      field_simp

/-- The radius, number of allowed changes, and activity gap stay fixed
as the mesh shrinks. The center and length of the interval are arbitrary. -/
theorem bounds (ν : CriticalState) (R : ℕ) (X : ℝ → SpinConfiguration → ℝ)
    (hc : ∀ a, 0 < a → Continuous (X a)) (hl : ∀ a, 0 < a → LocalIncrement R (X a))
    (h : ∃ d D : ℝ, 0 < d ∧ d ≤ 1 ∧ 0 < D ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ), ∃ s : Finset Site,
      D / a ^ 3 ≤ (s.card : ℝ) ∧ (∀ x ∈ s, ∀ y ∈ s, x ≠ y → apart R x y) ∧
      ∀ x ∈ s, Active R (X a) d x) :
    ∃ c M : ℝ, 0 < c ∧ 0 < M ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      c / a ^ 3 ≤ (∫ σ, (X a σ) ^ 2 ∂ν.val.toMeasure) ∧
      ∀ b L : ℝ, 0 ≤ L →
        ν.val.toMeasure.real {σ | |X a σ - b| ≤ L} ≤
          M * (1 + L) * a ^ (3 / 2 : ℝ) := by
  obtain ⟨d, D, hd, hd', hD, hp⟩ := h
  have hb := constant_pos R
  refine ⟨D * d ^ 2 / constant R ^ 2, constant R / (Real.sqrt D * d),
    by positivity, by positivity, ?_⟩
  filter_upwards [hp, self_mem_nhdsWithin] with a hpa ha
  change 0 < a at ha
  obtain ⟨s, hn, hsep, hactive⟩ := hpa
  have hn' : 0 < Fintype.card ↥s := by
    rw [Fintype.card_coe]
    exact Nat.cast_pos.mp ((div_pos hD (pow_pos ha 3)).trans_le hn)
  obtain ⟨hm, hi⟩ := infinite_bounds ν (X a) (hc a ha) hn' hd.le hd'
    (eventual_blocks criticalBeta (hl a ha) hsep hactive)
  rw [Fintype.card_coe] at hm hi
  refine ⟨?_, fun b L hL => interval_scale ha hd hD hb hn hL (hi b L hL)⟩
  calc
    _ = D / a ^ 3 * d ^ 2 / constant R ^ 2 := by ring
    _ ≤ _ := (div_le_iff₀ (pow_pos hb _)).mpr
      ((mul_le_mul_of_nonneg_right hn (sq_nonneg _)).trans (hm.trans_eq (mul_comm _ _)))

end StressTensor.IsingIII.Covariance.Template.Block
end
