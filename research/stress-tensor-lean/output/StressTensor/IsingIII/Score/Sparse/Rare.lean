module

public import StressTensor.IsingIII.Score.Sparse.RareGroup
import StressTensor.IsingIII.Score.Sparse.FreePattern

/-! One prescribed cube pattern makes its center positive and all
opposite neighbors disagree. Finite energy provides a uniform lower
bound for this pattern even after weighting by the remaining groups. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open MeasureTheory QFTModel.Ising3D
open StressTensor.IsingIII.Fluctuation

private def cube (x : Site) : Finset Site :=
  (box 1).map (Equiv.addRight x).toEmbedding

private theorem mem_cube (x y : Site) : y ∈ cube x ↔ close x y := by
  constructor
  · intro hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hy
    intro i
    change |u i + x i - x i| ≤ 1
    rw [add_sub_cancel_right]
    exact abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hu i))
  intro hy
  refine Finset.mem_map.mpr ⟨y - x, ?_, sub_add_cancel y x⟩
  exact Fintype.mem_piFinset.mpr fun i => Finset.mem_Icc.mpr (abs_le.mp (hy i))

private def orthant (x : Site) : SpinConfiguration :=
  fun y => decide (∀ i, x i ≤ y i)

private theorem orthant_bit (x : Site) : bit x (orthant x) = 1 := by
  have hb : balanced x (orthant x) := by
    intro i
    have hp : orthant x (x + Pi.single i 1) = true := by
      apply decide_eq_true
      intro j
      simp only [Pi.add_apply, Pi.single_apply]
      split <;> omega
    have hm : orthant x (x - Pi.single i 1) = false := by
      apply decide_eq_false
      intro he
      have hi := he i
      simp at hi
    simp [hp, hm]
  simp [bit, hb, spinValue, orthant]

private theorem orthant_le_mark (x : Site) (σ : SpinConfiguration) :
    pattern (cube x) (orthant x) σ ≤ mark x σ := by
  unfold pattern
  split
  next h =>
    have he := bit_local (x := x) (σ := σ) (τ := orthant x)
      (fun y hy => h y ((mem_cube x y).mpr hy))
    simp [mark, he, orthant_bit]
  unfold mark
  split <;> simp

/-- The positive balanced mark has a uniform conditional lower bound. -/
theorem mark_bound (ν : CriticalState) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ MarkBound ν p := by
  obtain ⟨q, hq, hq', h⟩ := pattern_lower ν
  have hn : 0 < (box 1).card := by
    apply Finset.card_pos.mpr
    exact ⟨0, by simp [box, Fintype.mem_piFinset]⟩
  refine ⟨q ^ (box 1).card, pow_pos hq _, pow_lt_one₀ hq.le hq' hn.ne', ?_⟩
  intro x F hc hf hfix
  have he := h (cube x) (orthant x) F hc hf (fun y hy => hfix y ((mem_cube x y).mp hy))
  rw [show (cube x).card = (box 1).card from Finset.card_map _] at he
  have hi (g : SpinConfiguration → ℝ) (hg : Continuous g) :
      Integrable (fun σ => F σ * g σ) ν.val.toMeasure :=
    (hc.mul hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  exact he.trans (integral_mono (hi _ (continuous_pattern _ _)) (hi _ (continuous_mark x))
    (fun σ => mul_le_mul_of_nonneg_left (orthant_le_mark x σ) (hf σ)))

/-- The support of a product of sparse factors has exponentially small
mass in the number of groups at each fixed group size. -/
theorem rare (ν : CriticalState) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧ ∀ (k n : ℕ) (x : Site) (S : ℕ → Finset Site),
      Layout k x S → ν.val.toMeasure.real {σ | weightOf S n σ ≠ 0} ≤
        (1 - p ^ (6 * k)) ^ n := by
  obtain ⟨p, hp, hp', hb⟩ := mark_bound ν
  exact ⟨p, hp, hp', fun _ n _ _ h => rare_of_mark hp.le hp'.le hb h n⟩

end StressTensor.IsingIII.Score.Sparse
end
