module

public import UniqueCFT.Selection.PotentialRadius
public import UniqueCFT.Selection.Loop.Shift
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Ring

/-! A one-radius bound after smoothing is stable under any bounded
real shift selected from the reference square. The same estimate can
be used once for each coordinate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Real Filter Set

variable {α a b t : ℝ} {Y : ℝ → ℝ} {ξ : ℝ × ℝ → ℝ}

def squareFactor (α a b : ℝ) := exp (α * max |a| |b|)

theorem squareFactor_pos (α a b : ℝ) : 0 < squareFactor α a b := exp_pos _

def squareSignal (α t : ℝ) (Y : ℝ → ℝ) (ξ : ℝ × ℝ → ℝ)
    (z : (ℝ × ℝ) × ℝ) := timeKernel α (z.2 - t) * Y (z.2 + ξ z.1)

private theorem shift_integrable (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y)
    (x : ℝ) :
    Integrable (fun v => timeKernel α (v - t) * Y (v + x)) := by
  have hi := h.shift hα hm x
  apply (Integrable.comp_add_right hi (-t)).congr
  refine Eventually.of_forall fun v => ?_
  dsimp only
  rw [show t + x + (v + -t) = v + x by ring,sub_eq_add_neg]

private theorem shift_average (α t x : ℝ) (Y : ℝ → ℝ) :
    (∫ v, timeKernel α (v - t) * Y (v + x)) = smooth α Y (t + x) := by
  rw [← integral_add_left_eq_self _ t, smooth]
  simp only [add_sub_cancel_left,add_right_comm t _ x]

theorem Weighted.square (h : Weighted α Y t) (hα : 0 < α) (hm : Measurable Y)
    (hp : ∀ u, 0 ≤ Y u) (hab : a < b) (hx : Measurable ξ)
    (he : ∀ᵐ z ∂labelSquare a b, ξ z ∈ Ioo a b) :
    Integrable (squareSignal α t Y ξ) (radiusLaw a b) ∧
      (∫ z, squareSignal α t Y ξ z ∂radiusLaw a b) ≤ squareFactor α a b * smooth α Y t := by
  have := labelSquare.probability hab
  have hmeas : Measurable (squareSignal α t Y ξ) :=
    ((measurable_kernel α).comp (measurable_snd.sub measurable_const)).mul
      (hm.comp (measurable_snd.add (hx.comp measurable_fst)))
  have hu : ∀ᵐ z ∂labelSquare a b, (∫ v, squareSignal α t Y ξ (z,v)) ≤
      squareFactor α a b * smooth α Y t := by
    filter_upwards [he] with z hz
    have hx' : |ξ z| ≤ max |a| |b| := abs_le.mpr
      ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hz.1.le),
        hz.2.le.trans ((le_abs_self _).trans (le_max_right _ _))⟩
    exact (shift_average α t (ξ z) Y).le.trans (h.shift_le hα hm hp hx')
  have hi : Integrable (squareSignal α t Y ξ) (radiusLaw a b) := by
    apply (integrable_prod_iff hmeas.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun z => shift_integrable h hα hm (ξ z),?_⟩
    apply (integrable_const (squareFactor α a b * smooth α Y t)).mono'
      (hmeas.stronglyMeasurable.norm.integral_prod_right.aestronglyMeasurable)
    filter_upwards [hu] with z hz
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [squareSignal,Real.norm_of_nonneg (mul_nonneg (timeKernel_nonneg hα _) (hp _))]
    exact hz
  refine ⟨hi,?_⟩
  unfold radiusLaw observationLaw
  rw [integral_prod _ hi]
  exact (integral_mono_ae hi.integral_prod_left (integrable_const _) hu).trans_eq
    (by rw [integral_const, probReal_univ, one_smul])

end UniqueCFT.Selection.Loop
end
