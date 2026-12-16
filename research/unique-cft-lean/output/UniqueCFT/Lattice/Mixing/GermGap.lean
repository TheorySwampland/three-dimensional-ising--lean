module

public import UniqueCFT.Lattice.Mixing.GermMoment
public import UniqueCFT.Lattice.Mixing.PinnedGap
import Mathlib.Tactic.Ring

/-!
# Increment of a critical-state prediction

A uniform two-block odds estimate on large free boxes controls the
infinite-volume posterior even after an arbitrary fixed spin record.
The target observable is only required to be bounded on its finite support.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open MeasureTheory Entropy Filter
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Record

variable {ν : CriticalState} {T A B : Finset Site} {ε : ℝ}

/-- An odds hypothesis only on eventual finite volumes, uniformly in
the background field. -/
def BoxOdds (B T : Finset Site) (ε : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ f, CrossRatioBound
    (blockWeight (boxJ n) f (boxFragment n B) (boxFragment n T)) (1 + ε)

lemma critical_record_gap (ν : CriticalState) (he : 0 ≤ ε) (h : BoxOdds B T ε)
    (b : Pattern B) (a : Pattern A) (t : Pattern T) :
    |triple ν.val b a t * ν.val.toMeasure.real (cylinder a) -
      pair ν.val B A b a * pair ν.val T A t a| ≤
      ε * (pair ν.val B A b a * pair ν.val T A t a) := by
  have ht := (UniqueCFT.Transfer.tendsto_pair ν b a).mul (UniqueCFT.Transfer.tendsto_pair ν t a)
  apply le_of_tendsto_of_tendsto (((UniqueCFT.Transfer.tendsto_triple ν b a t).mul
    (UniqueCFT.Transfer.tendsto_eventProb ν (UniqueCFT.Transfer.cylinder_local a)
      (measurableSet_cylinder a))).sub ht).abs (ht.const_mul ε)
  filter_upwards [eventually_subset_box A, h] with n hn hbox
  obtain ⟨w, hw⟩ := box_preimage_pattern hn a
  have hresult := spinProb_record_gap (boxJ n) 0 _ _ _ w
    (box_preimage_local n b) (box_preimage_local n t) he hbox
  rw [← hw] at hresult
  simp only [box_event_eq]
  exact hresult

lemma ae_record_pos (ν : ProbabilityMeasure SpinConfiguration) (A : Finset Site) :
    ∀ᵐ σ ∂ν.toMeasure, 0 < ν.toMeasure.real (cylinder (readPattern A σ)) := by
  have h : ∀ᵐ σ ∂ν.toMeasure, ∀ a : Pattern A, σ ∈ cylinder a →
      0 < ν.toMeasure.real (cylinder a) := by
    refine ae_all_iff.mpr fun a => ?_
    rcases (show 0 ≤ ν.toMeasure.real (cylinder a) from measureReal_nonneg).eq_or_lt with hz | hp
    · apply ae_iff.mpr
      exact measure_mono_null (fun σ hs => by
        by_contra hσ
        exact hs (fun h' => (hσ h').elim)) ((measureReal_eq_zero_iff).mp hz.symm)
    · exact .of_forall fun _ _ => hp
  exact h.mono fun σ hσ => hσ (readPattern A σ) rfl

private lemma bounded_ratio_gap {X : Type*} [Fintype X] (p q f : X → ℝ)
    {P Q : ℝ} (hp : 0 < P) (hq : 0 < Q)
    (hQ : (∑ x, q x) = Q)
    (hf : ∀ x, |f x| ≤ 1) (h : ∀ x, |p x * Q - P * q x| ≤ ε * (P * q x)) :
    |(∑ x, p x * f x) / P - (∑ x, q x * f x) / Q| ≤ ε := by
  rw [div_sub_div _ _ hp.ne' hq.ne', abs_div, abs_of_pos (mul_pos hp hq), div_le_iff₀ (mul_pos hp hq),
    Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x, ε * (P * q x) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
      rw [show p x * f x * Q - P * (q x * f x) = (p x * Q - P * q x) * f x by ring,
        abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hf x)).trans (h x)
    _ = _ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hQ]

private lemma cylinder_union (A B : Finset Site) (σ : SpinConfiguration) :
    cylinder (readPattern (A ∪ B) σ) =
      cylinder (readPattern B σ) ∩ cylinder (readPattern A σ) := by
  ext τ
  change readPattern (A ∪ B) τ = readPattern (A ∪ B) σ ↔
    readPattern B τ = readPattern B σ ∧ readPattern A τ = readPattern A σ
  constructor
  · intro h
    exact ⟨funext fun i => congrFun h ⟨i.val, Finset.mem_union_right _ i.property⟩,
      funext fun i => congrFun h ⟨i.val, Finset.mem_union_left _ i.property⟩⟩
  · rintro ⟨hb, ha⟩
    funext i
    rcases Finset.mem_union.mp i.property with hi | hi
    · exact congrFun ha ⟨i.val, hi⟩
    · exact congrFun hb ⟨i.val, hi⟩

theorem recordPrediction_gap (ν : CriticalState) (A : Finset Site)
    (he : 0 ≤ ε) (h : BoxOdds B T ε) (F : SpinConfiguration → ℝ)
    (hf : ∀ σ, |F σ| ≤ 1) :
    ∀ᵐ σ ∂ν.val.toMeasure,
      |recordPrediction ν.val T (A ∪ B) F σ - recordPrediction ν.val T A F σ| ≤ ε := by
  filter_upwards [ae_record_pos ν.val A, ae_record_pos ν.val (A ∪ B)] with σ hA hAB
  apply bounded_ratio_gap (fun t => pair ν.val T (A ∪ B) t (readPattern (A ∪ B) σ))
    (fun t => pair ν.val T A t (readPattern A σ)) (fun t => F (extendSpin T t))
    hAB hA (Entropy.Transfer.col_pair ν.val T _) (fun _ => hf _)
  intro t
  have heq : pair ν.val T (A ∪ B) t (readPattern (A ∪ B) σ) =
      triple ν.val (readPattern B σ) (readPattern A σ) t := by
    rw [pair, triple, cylinder_union, ← Set.inter_assoc, Set.inter_comm (cylinder t)]
  rw [heq, cylinder_union]
  exact critical_record_gap ν he h (readPattern B σ) (readPattern A σ) t

end UniqueCFT.Mixing

end
