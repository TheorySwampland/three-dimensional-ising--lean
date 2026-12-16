module

public import UniqueCFT.Field.PlaneRemovalMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A quantitative bound from finitely many disjoint translations.
Positive strip tests of width 1/N have second moment at most C/N. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneRemoval

open Metric QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
  {N i j : ℕ} {δ : ℝ} {x : Point 2}

/-- Equally spaced translations. The displacement in the time coordinate
alone makes the translated strips disjoint. -/
def offset (δ : ℝ) (i : ℕ) : Point 2 := fun _ => i * δ

theorem offset_bound (hδ : 0 < δ) (hN : N * δ = 1) (hi : i ∈ Finset.range N) :
    dist (offset δ i) 0 ≤ 1 := by
  apply (dist_pi_le_iff zero_le_one).mpr
  intro k
  change dist ((i : ℝ) * δ) 0 ≤ 1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), ← hN]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.mem_range.mp hi).le) hδ.le

theorem offset_unique (hδ : 0 < δ)
    (hi : |(x - offset δ i) 0| < δ / 2) (hj : |(x - offset δ j) 0| < δ / 2) :
    i = j := by
  change |x 0 - i * δ| < δ / 2 at hi
  change |x 0 - j * δ| < δ / 2 at hj
  obtain ⟨hi₁, hi₂⟩ := abs_lt.mp hi
  obtain ⟨hj₁, hj₂⟩ := abs_lt.mp hj
  apply le_antisymm
  · by_contra! h
    have ht : (j : ℝ) + 1 ≤ i := by exact_mod_cast h
    linarith only [hi₁, hj₂, mul_le_mul_of_nonneg_right ht hδ.le]
  · by_contra! h
    have ht : (i : ℝ) + 1 ≤ j := by exact_mod_cast h
    linarith only [hi₂, hj₁, mul_le_mul_of_nonneg_right ht hδ.le]

theorem strip_second (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hδ : 0 < δ) (hN : N * δ = 1) {f G : RealTest}
    (hf : ∀ x, 0 ≤ f x) (hs : ∀ x, f x ≠ 0 → |x 0| < δ / 2)
    (hm : ∀ v : Point 2, dist v 0 ≤ 1 → ∀ x, f (x - v) ≤ G x) :
    (N : ℝ) * second μ f ≤ second μ G := by
  let F (i : ℕ) := f.compSubConstCLM ℝ (offset δ i)
  have hp (i : ℕ) (x : Point 2) : 0 ≤ F i x := hf _
  have hb (x : Point 2) : |(∑ i ∈ Finset.range N, F i) x| ≤ G x := by
    rw [sum_apply, abs_of_nonneg (Finset.sum_nonneg fun i _ => hp i x)]
    by_cases he : ∃ i ∈ Finset.range N, F i x ≠ 0
    · obtain ⟨i, hi, h⟩ := he
      rw [Finset.sum_eq_single_of_mem i hi]
      · exact hm _ (offset_bound hδ hN hi) x
      · intro j _ hj
        by_contra hn
        exact hj (offset_unique hδ (hs _ hn) (hs _ h))
    · push Not at he
      rw [Finset.sum_eq_zero he]
      exact (hf _).trans (hm 0 (by simp) x)
  have hu := (second_sum hμ (Finset.range N) F hp).trans (second_mono hμ hb)
  simpa only [F, second_translate hμ, Finset.sum_const, Finset.card_range, nsmul_eq_mul] using hu

end UniqueCFT.PlaneRemoval
end
