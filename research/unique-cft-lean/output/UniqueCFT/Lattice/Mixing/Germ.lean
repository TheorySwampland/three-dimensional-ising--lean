module

public import UniqueCFT.Lattice.Mixing.GermBox
public import UniqueCFT.Lattice.Mixing.GermVariance

/-!
# Predicting a common germ from a bounded plane record

A finite upper reading which is close in mean square to a lower reading
can be approximated from a neighborhood on the separating plane. The
constant depends on the aspect ratio of the upper support and the
unobserved-plane clearance. No distance between the two readings is
required, and the predictor is independent of the lower reading.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open MeasureTheory Entropy
open ConstructiveQFT.Model.Ising3D.ScalingLimit

lemma recordMean_abs_le {V : Type*} [DecidableEq V] (ν : ProbabilityMeasure (V → Bool))
    (S A : Finset V) (F : (V → Bool) → ℝ) {M : ℝ} (hf : ∀ σ, |F σ| ≤ M) (a : Pattern A) :
    |recordMean ν S A F a| ≤ M := by
  have hm := (abs_nonneg _).trans (hf (fun _ => false))
  unfold recordMean
  rcases (show 0 ≤ ν.toMeasure.real (cylinder a) from measureReal_nonneg).eq_or_lt with hz | hz
  · rw [← hz, div_zero, abs_zero]
    exact hm
  rw [abs_div, abs_of_pos hz, div_le_iff₀ hz, mul_comm M, ← Entropy.Transfer.col_pair ν S a,
    Entropy.Transfer.col, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  rw [abs_mul, abs_of_nonneg (Entropy.Transfer.pair_nonneg ν s a)]
  exact mul_le_mul_of_nonneg_left (hf _) (Entropy.Transfer.pair_nonneg ν s a)

/-- Uniform recovery by the conditional mean, including for unbounded
sequences of finite spin tests. -/
theorem exists_germ_mean (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧ ∀ (o : Site) (R : ℕ), b ≤ R →
      ∀ S A T : Finset Site, (∀ x ∈ S, 0 ≤ x 0) → (∀ x ∈ A, x 0 = 0) →
      (∀ x ∈ T, x 0 ≤ 0) → (∀ x ∈ S, latticeRadius (x - o) ≤ k * R) →
      (∀ x ∈ S, ∀ y : Site, y 0 = 0 → y ∉ A → R ≤ latticeRadius (y - x)) →
      ∀ F G : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T G →
        (∫ σ, (F σ - recordMean ν.val S A F (readPattern A σ)) ^ 2 ∂ν.val.toMeasure) ≤
          C * ∫ σ, (F σ - G σ) ^ 2 ∂ν.val.toMeasure := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_germ_lower ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR S A T hs ha ht hnear hfar F G lf lg
  exact recordMean_error_le ν.val (h o R hR S A T hs ha ht hnear hfar) lf lg

/-- The output is a function of only the prescribed finite plane pattern. -/
theorem exists_germ_record (ν : CriticalState) (k : ℕ) (hk : 0 < k) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧ ∀ (o : Site) (R : ℕ), b ≤ R →
      ∀ S A T : Finset Site, (∀ x ∈ S, 0 ≤ x 0) → (∀ x ∈ A, x 0 = 0) →
      (∀ x ∈ T, x 0 ≤ 0) → (∀ x ∈ S, latticeRadius (x - o) ≤ k * R) →
      (∀ x ∈ S, ∀ y : Site, y 0 = 0 → y ∉ A → R ≤ latticeRadius (y - x)) →
      ∀ F G : SpinConfiguration → ℝ, SpinLocal S F → SpinLocal T G →
        ∃ H : Pattern A → ℝ, (∫ σ, (F σ - H (readPattern A σ)) ^ 2 ∂ν.val.toMeasure) ≤
          C * ∫ σ, (F σ - G σ) ^ 2 ∂ν.val.toMeasure := by
  obtain ⟨b, C, hb, hC, h⟩ := exists_germ_mean ν k hk
  refine ⟨b, C, hb, hC, ?_⟩
  intro o R hR S A T hs ha ht hnear hfar F G lf lg
  exact ⟨recordMean ν.val S A F, h o R hR S A T hs ha ht hnear hfar F G lf lg⟩

end UniqueCFT.Mixing

end
