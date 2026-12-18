module

public import StressTensor.Local.Cell
public import UniqueCFT.Observation.MixtureFactor
import Mathlib.MeasureTheory.Integral.Prod

/-! Exact column cancellation when a second observation is added. We use
an orthogonal splitting into the old and the new report, with an arbitrary
signal and tangent on the new component. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local

open MeasureTheory ProbabilityTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω E B F : Type*} [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- First coordinate of an orthogonal split. -/
def retained (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (y : E) : B := (Gaussian.split L y).1

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S V : Ω → E)

theorem retained_add (v w : E) : retained L (v+w) = retained L v + retained L w := by
  simp [retained, Gaussian.split]

theorem inner_split (v w : E) :
    ⟪v, w⟫ = ⟪retained L v, retained L w⟫ +
      ⟪(Gaussian.split L v).2, (Gaussian.split L w).2⟫ := by
  rw [← L.inner_map_map v w, WithLp.prod_inner_apply]
  rfl

/-- An orthogonal report component that is pure noise along the whole
first-order path can be discarded pointwise. -/
theorem score_project (hS : ∀ i, interiorSignal L S i = 0)
    (hV : ∀ i, interiorSignal L V i = 0) (y : E) :
    score p S V y = score p (exterior L S) (exterior L V) (retained L y) := by
  have hk (i) : Gaussian.kernel (S i) y =
      Gaussian.kernel (exterior L S i) (retained L y) := by
    rw [Gaussian.kernel_split L]
    change _ * Gaussian.kernel (interiorSignal L S i) _ = _
    rw [hS, Gaussian.kernel_zero, mul_one]
    rfl
  have hv (i) : ⟪V i, y - S i⟫ = ⟪exterior L V i, retained L y - exterior L S i⟫ := by
    rw [inner_split L]
    change _ + ⟪interiorSignal L V i, _⟫ = _
    rw [hV, inner_zero_left, add_zero]
    simp [retained, exterior, Gaussian.split]
  simp only [score, posterior, density, hk, hv]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

/-- The component of the Gaussian score in the new subspace integrates
to zero for every fixed old report. -/
theorem project_integral (v s : E) (G : B → ℝ)
    (hi : MemLp (fun b => G (b + retained L s)) 2 (stdGaussian B)) :
    (∫ w, ⟪v, w⟫ * G (retained L (w + s)) ∂stdGaussian E) =
      ∫ b, ⟪retained L v, b⟫ * G (b + retained L s) ∂stdGaussian B := by
  let g (b : B) := G (b + retained L s)
  let v' := (Gaussian.split L v).2
  let f : B × F → ℝ := fun x => (⟪retained L v, x.1⟫ + ⟪v', x.2⟫) * g x.1
  have ib : MemLp (fun b => ⟪retained L v, b⟫) 2 (stdGaussian B) :=
    IsGaussian.memLp_dual _ (innerSL ℝ _) 2 (by simp)
  have jf : MemLp (fun y => ⟪v', y⟫) 2 (stdGaussian F) :=
    IsGaussian.memLp_dual _ (innerSL ℝ _) 2 (by simp)
  have ih : Integrable f ((stdGaussian B).prod (stdGaussian F)) :=
    ((ib.comp_measurePreserving measurePreserving_fst).add
      (jf.comp_measurePreserving measurePreserving_snd)).integrable_mul
        (hi.comp_measurePreserving measurePreserving_fst)
  have hmap := Gaussian.measurePreserving_split L
  have hfi : AEStronglyMeasurable f ((stdGaussian E).map (Gaussian.split L)) := by
    rw [hmap.map_eq]
    exact ih.aestronglyMeasurable
  have he := integral_map hmap.aemeasurable hfi
  rw [hmap.map_eq, integral_prod _ ih] at he
  have he' (w : E) : ⟪v,w⟫ * G (retained L (w+s)) = f (Gaussian.split L w) := by
    rw [retained_add, inner_split L]
    rfl
  simp_rw [he']
  rw [← he]
  refine integral_congr_ae (Filter.Eventually.of_forall fun b => ?_)
  have h0 : (∫ y, ⟪v',y⟫ ∂stdGaussian F) = 0 := integral_strongDual_stdGaussian (innerSL ℝ v')
  simp only [f, integral_mul_const, integral_add (integrable_const _)
    (jf.integrable (by norm_num : (1 : ENNReal) ≤ 2)), integral_const, probReal_univ,
    one_smul, h0, add_zero]
  rfl

variable (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)
include hp h1

/-- Pairing a score with any square-integrable old test forgets every
extra signal component, including its derivative. -/
theorem covariance_project (G : B → ℝ) (hg : Measurable G)
    (hi : ∀ i, MemLp (fun b => G (b + exterior L S i)) 2 (stdGaussian B)) :
    covariance (score p S V) (G ∘ retained L) (reportLaw p S) =
      covariance (score p (exterior L S) (exterior L V)) G (reportLaw p (exterior L S)) := by
  have hm : MeasurePreserving (retained L) (stdGaussian E) (stdGaussian B) :=
    Gaussian.measurePreserving_split_fst L
  have hf (i) : MemLp (fun w => (G ∘ retained L) (w + S i)) 2 (stdGaussian E) := by
    simp only [Function.comp_apply, retained_add]
    exact (hi i).comp_measurePreserving hm
  rw [covariance_score p S V hp h1 _ (hg.comp hm.measurable) hf,
    covariance_score _ _ _ hp h1 G hg hi]
  exact Finset.sum_congr rfl fun i _ => congrArg (p i * ·)
    (project_integral L (V i) (S i) G (hi i))

/-- The incremental score is centered against all old tests. This is a
conditional-mean identity, with no independence assumed for the signals. -/
theorem innovation_zero (G : B → ℝ) (hg : Measurable G)
    (hi : ∀ i, MemLp (fun b => G (b + exterior L S i)) 2 (stdGaussian B)) :
    covariance (score p S V - score p (exterior L S) (exterior L V) ∘ retained L)
      (G ∘ retained L) (reportLaw p S) = 0 := by
  have hm : MeasurePreserving (retained L) (reportLaw p S) (reportLaw p (exterior L S)) :=
    measurePreserving_exterior L p S hp h1
  have := probability_report p S hp h1
  have hs := score_memLp p (exterior L S) (exterior L V) hp h1
  have ht := memLp_report p (exterior L S) hp h1 G hg hi
  rw [covariance_sub_left (score_memLp p S V hp h1) (hs.comp_measurePreserving hm)
    (ht.comp_measurePreserving hm), covariance_project L p S V hp h1 G hg hi]
  rw [← covariance_map (by rw [hm.map_eq]; exact hs.aestronglyMeasurable)
    (by rw [hm.map_eq]; exact ht.aestronglyMeasurable) hm.aemeasurable, hm.map_eq, sub_self]

end StressTensor.Local
end
