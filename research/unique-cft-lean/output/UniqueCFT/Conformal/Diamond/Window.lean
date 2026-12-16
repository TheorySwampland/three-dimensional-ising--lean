module

public import UniqueCFT.Conformal.Diamond.Small
public import UniqueCFT.Conformal.Diamond.TestDerivative
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A translated field window and its spacetime smear. The translation
generators are taken in skew convention, so moving a derivative to the
real test contributes one minus sign. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation MeasureTheory Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- One window vector with translated readings. The differential of
the translation orbit is needed only on this vector. -/
structure Window (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  v : E
  U : Point 2 → E →L[ℝ] E
  r : Reading E
  continuous : ∀ ξ, Continuous fun x => U x ξ
  isometry : ∀ x ξ, ‖U x ξ‖ = ‖ξ‖
  differentiable : Differentiable ℝ (fun x => U x v)
  tangent : ∀ x a, fderiv ℝ (fun y => U y v) x a = U x (r.P a)

namespace Window

variable (w : Window E) {f : Point 2 → ℝ}

/-- The integrand of the spacetime smear. -/
def sample (f : Point 2 → ℝ) (ξ : E) (x : Point 2) : E := f x • w.U x ξ

/-- Translation smear at a fixed vector. -/
def smear (f : Point 2 → ℝ) (ξ : E) : E := ∫ x, w.sample f ξ x

/-- Field obtained by smearing the original window. -/
def field (f : Point 2 → ℝ) : E := w.smear f w.v

theorem integrable_sample (hf : LocalTest f) (ξ : E) : Integrable (w.sample f ξ) :=
  (hf.1.continuous.smul (w.continuous ξ)).integrable_of_hasCompactSupport
    (hf.2.smul_right (f' := fun x => w.U x ξ))

theorem norm_smear (f : Point 2 → ℝ) (ξ : E) :
    ‖w.smear f ξ‖ ≤ (∫ x, |f x|) * ‖ξ‖ := by
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [sample, norm_smul, w.isometry, Real.norm_eq_abs, integral_mul_const]

/-- Translate a constant derivative onto a compact test. -/
theorem smear_translation (hf : LocalTest f) (a : Point 2) :
    w.smear f (w.r.P a) = w.field (shiftDerivative f a) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Point 2)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 3 => (volume : Measure ℝ))
  have hr : Integrable (fun x => fderiv ℝ f x a • w.U x w.v) := by
    have hp : Continuous (fun x => fderiv ℝ f x a) :=
      (hf.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hp.smul (w.continuous _)).integrable_of_hasCompactSupport
      ((hf.2.fderiv_apply ℝ a).smul_right (f' := fun x => w.U x w.v))
  have hl : Integrable (fun x => f x • fderiv ℝ (fun y => w.U y w.v) x a) := by
    simp_rw [w.tangent]
    exact w.integrable_sample hf _
  have he := integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable hr hl
    (w.integrable_sample hf _) (fun x _ => hf.1.differentiable (by simp) x)
    (fun x _ => w.differentiable x)
  simpa only [smear, field, sample, shiftDerivative, w.tangent, neg_smul, integral_neg] using he

/-- The origin term disappears after smearing with any fixed test. -/
theorem tendsto_smear_origin {u : ℝ → Window E} {c : ℝ}
    (ht : Tendsto (fun h => (u h).r.origin (c*h)) (𝓝[>] 0) (𝓝 0)) (f : Point 2 → ℝ) :
    Tendsto (fun h => (u h).smear f ((u h).r.origin (c*h))) (𝓝[>] 0) (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hv := ht.norm.const_mul (∫ x, |f x|)
  rw [norm_zero, mul_zero] at hv
  exact squeeze_zero (fun _ => norm_nonneg _) (fun h => (u h).norm_smear f _) hv

end Window
end UniqueCFT.Diamond
end
