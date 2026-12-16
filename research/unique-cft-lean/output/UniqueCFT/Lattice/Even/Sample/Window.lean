module

public import UniqueCFT.Lattice.Even.WickReadout
public import UniqueCFT.Lattice.Even.Cosine
public import UniqueCFT.Lattice.TwoPoint.Test
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.Linarith

/-!
# Compact windows for product sampling

A nonzero compactly supported product test has compactly supported
factors. A common observation ball contains each of them with room for
one mesh step, and the product retains its mass on the restricted volume.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Sampling

open MeasureTheory Filter Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {n : ℕ} {f : Fin n → RealTest} {R : ℝ}

/-- Extract a single radius for all factors without making any assumption
on their individual signs. -/
lemma productWindow (hc : HasCompactSupport (productWeight f))
    (hm : (∫ y, productWeight f y) = 1) :
    ∃ R : ℝ, 0 < R ∧
      (∀ i, HasCompactSupport (f i : Point 2 → ℝ)) ∧
      ∀ i x, f i x ≠ 0 → ‖x‖ + 1 ≤ R := by
  obtain ⟨y, hy⟩ : ∃ y, productWeight f y ≠ 0 := by
    by_contra! h
    simp [h] at hm
  have ht : IsCompact (tsupport (productWeight f)) := hc
  obtain ⟨r, hr⟩ := ht.isBounded.subset_closedBall 0
  have hb (i : Fin n) (x : Point 2) (hx : f i x ≠ 0) : ‖x‖ ≤ r := by
    let z := Function.update y i x
    have hz : productWeight f z ≠ 0 := by
      unfold productWeight at hy ⊢
      refine Finset.prod_ne_zero_iff.mpr fun k hk => ?_
      by_cases h : k = i
      · subst k
        simpa [z] using hx
      · simpa only [z, Function.update_of_ne h] using Finset.prod_ne_zero_iff.mp hy k hk
    have hnorm := mem_closedBall.mp (hr (subset_tsupport _ (Function.mem_support.mpr hz)))
    rw [dist_zero_right] at hnorm
    simpa [z] using (norm_le_pi_norm z i).trans hnorm
  refine ⟨max r 0 + 1, by positivity, ?_, ?_⟩
  · intro i
    apply (isCompact_closedBall (0 : Point 2) r).of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ isClosed_closedBall
    exact fun x hx => mem_closedBall.mpr (by rw [dist_zero_right]; exact hb i x hx)
  · exact fun i x hx => add_le_add_left ((hb i x hx).trans (le_max_left _ _)) _

lemma common_test_bound (f : Fin n → RealTest) :
    ∃ B : ℝ, ∀ i x, |f i x| ≤ B := by
  refine ⟨∑ i, ‖(f i).toBoundedContinuousFunction‖, fun i x => ?_⟩
  exact ((f i).toBoundedContinuousFunction.norm_coe_le_norm x).trans
    (Finset.single_le_sum (f := fun i => ‖(f i).toBoundedContinuousFunction‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ i))

lemma productWeight_local_mass (hs : ∀ i x, f i x ≠ 0 → ‖x‖ + 1 ≤ R) :
    (∫ y, productWeight f y ∂configurationVolume R n) = ∫ y, productWeight f y := by
  unfold productWeight configurationVolume
  rw [integral_fintype_prod_eq_prod, integral_fintype_prod_volume_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold localVolume
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro x hx
  by_contra hn
  exact hx (mem_closedBall.mpr (by rw [dist_zero_right]; linarith only [hs i x hn]))

lemma integrable_productWeight (f : Fin n → RealTest) (R : ℝ) :
    Integrable (productWeight f) (configurationVolume R n) := by
  obtain ⟨B, hb⟩ := common_test_bound f
  refine Integrable.fintype_prod (μ := fun _ : Fin n => localVolume R)
    (f := fun i x => f i x) fun i => ?_
  exact (integrable_const B).mono' (f i).continuous.measurable.aestronglyMeasurable
    (.of_forall fun x => by rw [Real.norm_eq_abs]; exact hb i x)

lemma normalized_mixed_eq (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} (ha : 0 < a) (f : Fin n → RealTest) :
    mixedMoment (normalizedFieldLaw ν p a) f =
      ∫ σ, ∏ i, normalizedMagnetization ν p a σ (f i) ∂ν.val.toMeasure := by
  rw [mixedMoment, normalizedFieldLaw, ProbabilityMeasure.toMeasure_map]
  have h : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  exact integral_map (normalized_continuous ν p ha).measurable.aemeasurable
    h.measurable.aestronglyMeasurable

end UniqueCFT.Sampling

end
