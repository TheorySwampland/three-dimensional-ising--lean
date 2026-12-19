module

public import QFTInfra.Foundation.Spacetime
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transfer a real directional derivative between complex-valued functions
on configuration space. Only the test needs global regularity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Boundary

open MeasureTheory QFTInfra.Foundation

variable {n : ℕ} {f a : Config 2 n → ℂ} {K : Set (Config 2 n)}

private theorem integrable_mul_test (ha : Continuous a) (hc : HasCompactSupport a)
    (hf : ∀ x ∈ tsupport a, ContinuousAt f x) :
    Integrable (fun x => f x * a x) volume :=
  (continuous_of_tsupport fun x hx =>
    (hf x (tsupport_mul_subset_right hx)).mul ha.continuousAt).integrable_of_hasCompactSupport
      hc.mul_left

/-- Integration by parts for a compact test. The kernel may have singularities
away from the compact set, and the product is complex bilinear. -/
theorem parts (hK : IsCompact K) (ha : ContDiff ℝ 1 a) (hs : ∀ x ∉ K, a x = 0)
    (hf : ∀ x ∈ K, ContDiffAt ℝ 1 f x) (v : Config 2 n) :
    Integrable (fun x => fderiv ℝ f x v * a x) volume ∧
    Integrable (fun x => f x * fderiv ℝ a x v) volume ∧
    (∫ x, fderiv ℝ f x v * a x) = -(∫ x, f x * fderiv ℝ a x v) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have ht : tsupport a ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (hs x hn)
  have hc : HasCompactSupport a := hK.of_isClosed_subset (isClosed_tsupport _) ht
  have hd : tsupport (fun x => fderiv ℝ a x v) ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro x hx
    by_contra hn
    have he := fderiv_of_notMem_tsupport ℝ (mt (@ht x) hn)
    exact hx (by simp only [he, zero_apply])
  have hi : Integrable (fun x => fderiv ℝ f x v * a x) volume :=
    integrable_mul_test ha.continuous hc fun x hx =>
      ((hf x (ht hx)).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hj : Integrable (fun x => f x * fderiv ℝ a x v) volume :=
    integrable_mul_test ((ha.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      (hc.fderiv_apply ℝ v) fun x hx => (hf x (hd hx)).continuousAt
  have hab : Integrable (fun x => f x * a x) volume :=
    integrable_mul_test ha.continuous hc fun x hx => (hf x (ht hx)).continuousAt
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hi hj hab
    (fun x hx => (hf x (ht hx)).differentiableAt one_ne_zero)
    (fun x _ => ha.differentiable one_ne_zero x)
  exact ⟨hi, hj, neg_eq_iff_eq_neg.mp he.symm⟩

end StressTensor.IsingIII.DoubleCone.Boundary
end
