module

public import StressTensor.Affine.Norm.Basic
public import StressTensor.Local.Precision
import Mathlib.Tactic.Ring

/-! Orthogonal conditioning of the score at fixed data. The exterior
posterior here uses the full model, independently of the input law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open MeasureTheory UniqueCFT.Observation
open UniqueCFT.Observation.Mixture
open scoped RealInnerProductSpace

variable {Ω X E B F : Type*} [Fintype Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- First variation of the finite mixture likelihood at a fixed report. -/
def tangentDensity (p : Ω → ℝ) (S V : Ω → E) (y : E) : ℝ :=
  ∑ i, p i * (Gaussian.kernel (S i) y * ⟪V i, y - S i⟫)

def conditionalTangent (q : X → Ω → ℝ) (S V : Ω → F) (z : X × F) : ℝ :=
  tangentDensity (q z.1) S V z.2

def conditionalScore (q : X → Ω → ℝ) (S V : Ω → F) (z : X × F) : ℝ :=
  Local.score (q z.1) S V z.2

theorem conditional_weight (q : X → Ω → ℝ) (S V : Ω → F)
    (hq : ∀ x i, 0 ≤ q x i) (h1 : ∀ x, ∑ i, q x i = 1) (z : X × F) :
    conditionalDensity q S z * conditionalScore q S V z = conditionalTangent q S V z :=
  Local.weighted_score _ _ _ _ (density_pos (q z.1) S (hq _) (h1 _) z.2).ne'

theorem measurable_conditionalScore [MeasurableSpace X] [MeasurableSpace F] [BorelSpace F]
    (q : X → Ω → ℝ) (S V : Ω → F) (mq : ∀ i, Measurable fun x => q x i) :
    Measurable (conditionalScore q S V) := by
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.mul ?_ ?_
  · exact (((mq i).comp measurable_fst).mul
      ((Gaussian.continuous_kernel (S i)).measurable.comp measurable_snd)).div
      (measurable_conditionalDensity q S mq)
  · exact (show Continuous (fun y : F => ⟪V i, y - S i⟫) from
      continuous_const.inner (continuous_id.sub continuous_const)).measurable.comp measurable_snd

variable (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (p : Ω → ℝ) (S V : Ω → E)
  (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

include hp h1

theorem posterior_split (y : E) (i : Ω) :
    posterior p S y i =
      posterior (posterior p (exterior L S) (Gaussian.split L y).1)
        (interiorSignal L S) (Gaussian.split L y).2 i := by
  unfold posterior
  rw [density_factor L p S hp h1, Gaussian.kernel_split L]
  unfold interiorDensity conditionalDensity exterior interiorSignal posterior
  ring

theorem score_split (hV : ∀ i, exterior L V i = 0) (y : E) :
    Local.score p S V y = conditionalScore (posterior p (exterior L S))
      (interiorSignal L S) (interiorSignal L V) (Gaussian.split L y) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [posterior_split L p S hp h1, Local.inner_split L]
  change _ * (⟪exterior L V i, _⟫ + _) = _
  rw [hV, inner_zero_left, zero_add]
  simp only [interiorSignal, Gaussian.split, map_sub, WithLp.ofLp_sub, Prod.snd_sub]

end StressTensor.Affine.Norm
end
