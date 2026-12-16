module

public import UniqueCFT.Analysis.OddsVariance
public import UniqueCFT.Entropy.Transfer.Pattern
public import UniqueCFT.Lattice.Mixing.Test
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Prediction on a finite record

The conditional mean on a record A is fixed before the opposite test
is chosen. A lower comparison on each fiber turns an approximate copy
of a local reading into a prediction from the record alone.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open MeasureTheory Entropy
open Entropy.Transfer (pair triple)

variable {V : Type*} [DecidableEq V] (ν : ProbabilityMeasure (V → Bool))
  (S A T : Finset V)

lemma pattern_triple_integral (f : Pattern A → Pattern S → Pattern T → ℝ) :
    (∫ σ, f (readPattern A σ) (readPattern S σ) (readPattern T σ) ∂ν.toMeasure) =
      ∑ a, ∑ s, ∑ t, triple ν s a t * f a s t := by
  let X := fun σ : V → Bool => (readPattern A σ, readPattern S σ, readPattern T σ)
  let F := fun u : Pattern A × Pattern S × Pattern T => f u.1 u.2.1 u.2.2
  have read (L : Finset V) : Measurable (readPattern L) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  have hx : Measurable X := (read A).prodMk ((read S).prodMk (read T))
  change (∫ σ, F (X σ) ∂ν.toMeasure) = _
  rw [← integral_map hx.aemeasurable (measurable_of_finite F).aestronglyMeasurable,
    integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  have he : X ⁻¹' {(a, s, t)} = (cylinder s ∩ cylinder t) ∩ cylinder a := by
    ext σ
    simp only [X, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, cylinder,
      Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
  rw [Measure.real_def, Measure.map_apply hx (measurableSet_singleton _), he, smul_eq_mul]
  rfl

variable {S A T}

lemma triple_row (T : Finset V) (s : Pattern S) (a : Pattern A) :
    ∑ t : Pattern T, triple ν s a t = pair ν S A s a := by
  simp only [triple, Set.inter_right_comm (cylinder s) _ (cylinder a)]
  exact sum_inter_cylinder ν T ((measurableSet_cylinder s).inter (measurableSet_cylinder a))

lemma triple_column (S : Finset V) (a : Pattern A) (t : Pattern T) :
    ∑ s : Pattern S, triple ν s a t = pair ν T A t a := by
  simp only [triple, Set.inter_comm _ (cylinder t), Set.inter_right_comm (cylinder t) _ (cylinder a)]
  exact sum_inter_cylinder ν S ((measurableSet_cylinder t).inter (measurableSet_cylinder a))

lemma triple_total (S T : Finset V) (a : Pattern A) :
    (∑ s : Pattern S, ∑ t : Pattern T, triple ν s a t) = ν.toMeasure.real (cylinder a) := by
  simp_rw [triple_row]
  exact Entropy.Transfer.col_pair ν S a

/-- The predictor depends on the joint law of the near test and the
record alone, with the value zero on a null record. -/
def recordMean (S A : Finset V) (F : (V → Bool) → ℝ) (a : Pattern A) : ℝ :=
  (∑ s, pair ν S A s a * F (extendSpin S s)) / ν.toMeasure.real (cylinder a)

theorem recordMean_error_le {C : ℝ}
    (hl : ∀ (s : Pattern S) (a : Pattern A) (t : Pattern T),
      pair ν S A s a * pair ν T A t a ≤ C * triple ν s a t * ν.toMeasure.real (cylinder a))
    {F G : (V → Bool) → ℝ} (hf : SpinLocal S F) (hg : SpinLocal T G) :
    (∫ σ, (F σ - recordMean ν S A F (readPattern A σ)) ^ 2 ∂ν.toMeasure) ≤
      C * ∫ σ, (F σ - G σ) ^ 2 ∂ν.toMeasure := by
  let f := fun s => F (extendSpin S s)
  let g := fun t => G (extendSpin T t)
  have h₁ := pattern_triple_integral ν S A T (fun a s _ => (f s - recordMean ν S A F a) ^ 2)
  have h₂ := pattern_triple_integral ν S A T (fun _ s t => (f s - g t) ^ 2)
  have hF (σ : V → Bool) : f (readPattern S σ) = F σ := hf.factor σ
  have hG (σ : V → Bool) : g (readPattern T σ) = G σ := hg.factor σ
  simp only [hF, hG] at h₁ h₂
  rw [h₁, h₂, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have hm (s : Pattern S) (t : Pattern T) :
      (∑ t' : Pattern T, triple ν s a t') * (∑ s' : Pattern S, triple ν s' a t) ≤
        C * triple ν s a t * (∑ s' : Pattern S, ∑ t' : Pattern T, triple ν s' a t') := by
    rw [triple_total, triple_row, triple_column]
    exact hl s a t
  have h := doeblin_variance (fun s t => triple ν s a t) (fun _ _ => measureReal_nonneg) hm f g
  dsimp only at h
  rw [triple_total] at h
  simp only [triple_row] at h
  exact h

end UniqueCFT.Mixing

end
