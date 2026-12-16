module

public import UniqueCFT.Lattice.Mixing.GermChain
public import UniqueCFT.Lattice.Narrow.Bulk
import UniqueCFT.Lattice.Mirror.Cover.Predict
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prediction increments from thin and distant records

The first estimate concerns any set of plane sites in a tube around a
curve of bounded variation. The second concerns any additional finite
record far from the entire bulk test. Both are uniform in the original
record and are statements about the infinite-volume critical state.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Narrow.Power

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Mixing
open MeasureTheory Filter

variable (p : Power) (ν : CriticalState) (A : Finset Site) {a δ D s u v : ℝ}
    {γ : ℝ → ℂ} {ω : Circle × ℂ} {S T : Finset Site} {F : SpinConfiguration → ℝ}

theorem record_error (ha : 0 < a) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (hs : ∀ i ∈ S, i 0 = 0)
    (ht : ∀ i ∈ S, InTube γ u v δ (point a ω i))
    (hfar : ∀ i ∈ S, ∀ j ∈ T, D ≤ a * (latticeRadius (j - i) : ℝ))
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ σ, (recordPrediction ν.val T (A ∪ S) F σ -
      recordPrediction ν.val T A F σ) ^ 2 ∂ν.val.toMeasure) ≤
        (p.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (p.α - 1 / 2)) ^ 2 := by
  obtain ⟨m, P, hm, hp, hc, ho⟩ := p.bulk_cover ha hδ hD hsmall hγ hs ht hfar
  let ε := p.C * (3 * (δ + a) / D) ^ p.α
  have he : 0 ≤ ε := by have := p.hC; unfold ε; positivity
  have h := recordPrediction_error_of_cover ν A (Finset.range m) P (fun _ => ε) hp hc
    (fun _ _ => he) (fun i hi => Eventually.of_forall (ho i hi)) lf hf
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
  refine h.trans ?_
  have hbound : Real.sqrt m * ε ≤
      p.cost (eVariationOn γ (Set.Icc u v)).toReal D * (δ + a) ^ (p.α - 1 / 2) :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) (by norm_num)) he).trans
      (p.cost_bound (add_pos_of_nonneg_of_pos hδ ha) hD hsmall hm)
  have hsq := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) he) hbound 2
  rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq

theorem record_error_power (ha : 0 < a) (hδ : 0 ≤ δ) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * (δ + a) ≤ D) (hγ : BoundedVariationOn γ (Set.Icc u v))
    (hs : ∀ i ∈ S, i 0 = 0)
    (ht : ∀ i ∈ S, InTube γ u v δ (point a ω i))
    (hfar : ∀ i ∈ S, ∀ j ∈ T, D ≤ a * (latticeRadius (j - i) : ℝ))
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ σ, (recordPrediction ν.val T (A ∪ S) F σ -
      recordPrediction ν.val T A F σ) ^ 2 ∂ν.val.toMeasure) ≤
        p.cost (eVariationOn γ (Set.Icc u v)).toReal D ^ 2 * (δ + a) ^ (2 * p.α - 1) := by
  have h := p.record_error ν A ha hδ hD hsmall hγ hs ht hfar lf hf
  rw [mul_pow, ← Real.rpow_mul_natCast (add_nonneg hδ ha.le),
    show (p.α - 1 / 2) * ((2 : ℕ) : ℝ) = 2 * p.α - 1 by push_cast; ring] at h
  exact h

/-- The size of the far record is unrestricted. -/
theorem record_error_far (ha : 0 < a) (has : a ≤ s) (hD : 0 < D)
    (hsmall : 3 * (p.b : ℝ) * s ≤ D)
    (ht : ∀ i ∈ T, ∀ j ∈ T, a * (latticeRadius (j - i) : ℝ) ≤ 3 * s)
    (hfar : ∀ i ∈ T, ∀ j ∈ S, D ≤ a * (latticeRadius (j - i) : ℝ))
    (lf : SpinLocal T F) (hf : ∀ σ, |F σ| ≤ 1) :
    (∫ σ, (recordPrediction ν.val T (A ∪ S) F σ -
      recordPrediction ν.val T A F σ) ^ 2 ∂ν.val.toMeasure) ≤
        (p.C * (3 * s / D) ^ p.α) ^ 2 := by
  have hp := ha.trans_le has
  have hC := p.hC
  have he : 0 ≤ p.C * (3 * s / D) ^ p.α := by positivity
  rw [recordPrediction_increment ν.val lf Finset.subset_union_left]
  apply recordEnergy_increment_le ν A he _ lf hf
  refine Eventually.of_forall fun N f => crossRatio_reverse ?_
  exact p.physical ha has hD hsmall
    (fun _ hi _ hj => ht _ (mem_boxFragment.mp hi) _ (mem_boxFragment.mp hj))
    (fun _ hi _ hj => hfar _ (mem_boxFragment.mp hi) _ (mem_boxFragment.mp hj)) f

end UniqueCFT.Narrow.Power

end
