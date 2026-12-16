module

public import UniqueCFT.Selection.PotentialFixed
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! The inner-contact log labels are obtained by subtracting radii.
Their inverse is a contraction for the product maximum metric. The
Hausdorff measure formula on ℝ × ℝ therefore bounds the transferred
label law without a Jacobian lower bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Set Real MeasureTheory Filter
open scoped ENNReal

/-- From the inner radius and cap radius back to the two disk radii. -/
def outerLabels (p : ℝ × ℝ) : ℝ × ℝ := (log (exp p.1 + 2 * exp p.2), p.1)

/-- From the two disk radii to the inner radius and cap radius. -/
def innerLabels (p : ℝ × ℝ) : ℝ × ℝ := (p.2, log ((exp p.1 - exp p.2) / 2))

theorem measurable_innerLabels : Measurable innerLabels :=
  measurable_snd.prodMk (measurable_log.comp
    (((measurable_exp.comp measurable_fst).sub (measurable_exp.comp measurable_snd)).div_const _))

theorem outer_inner {p : ℝ × ℝ} (hp : p.2 < p.1) : outerLabels (innerLabels p) = p := by
  have h := half_pos (sub_pos.mpr (exp_lt_exp.mpr hp))
  simp only [outerLabels, innerLabels, exp_log h, mul_div_cancel₀ _ (two_ne_zero : (2:ℝ) ≠ 0), add_sub_cancel, log_exp]

private theorem outer_le {p q : ℝ × ℝ} {D : ℝ} (h : dist p q ≤ D) :
    (outerLabels p).1 ≤ (outerLabels q).1 + D := by
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff] at h
  have h₁ := exp_le_exp.mpr (show p.1 ≤ q.1 + D by linarith only [(abs_le.mp h.1).2])
  have h₂ := exp_le_exp.mpr (show p.2 ≤ q.2 + D by linarith only [(abs_le.mp h.2).2])
  rw [exp_add] at h₁ h₂
  change log (exp p.1 + 2 * exp p.2) ≤ log (exp q.1 + 2 * exp q.2) + D
  rw [← exp_le_exp, exp_add, exp_log (by positivity), exp_log (by positivity)]
  linarith only [h₁,h₂]

theorem outer_contraction : LipschitzWith 1 outerLabels := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro p q
  rw [NNReal.coe_one, one_mul, Prod.dist_eq, max_le_iff]
  constructor
  · rw [Real.dist_eq, abs_le]
    have h₁ := outer_le (p := p) (q := q) le_rfl
    have h₂ := outer_le (p := q) (q := p) (dist_comm q p).le
    constructor <;> linarith only [h₁,h₂]
  exact le_max_left _ _

theorem outer_volume (A : Set (ℝ × ℝ)) : volume (outerLabels '' A) ≤ volume A := by
  simpa using outer_contraction.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2) A

def box (a b : ℝ) := Icc a b ×ˢ Icc a b

def valid (a b : ℝ) := {p : ℝ × ℝ | p.2 < p.1 ∧ innerLabels p ∈ box a b}

theorem measurable_valid (a b : ℝ) : MeasurableSet (valid a b) :=
  (measurableSet_lt measurable_snd measurable_fst).inter
    (measurable_innerLabels (measurableSet_Icc.prod measurableSet_Icc))

variable {a b B : ℝ} {χ : ℝ × ℝ → ℝ}

theorem label_bound (hab : a < b) :
    ((labelSquare a b).restrict (valid a b)).map innerLabels ≤ labelSquare a b := by
  have := uniformLabel.probability hab
  have hv : (volume.prod volume : Measure (ℝ × ℝ)) = volume := rfl
  apply Measure.le_iff.mpr
  intro A hA
  rw [Measure.map_apply measurable_innerLabels hA, Measure.restrict_apply (measurable_innerLabels hA),
    labelSquare, uniformLabel, Measure.prod_smul_left, Measure.prod_smul_right,
    Measure.prod_restrict, hv]
  simp only [smul_apply, smul_eq_mul]
  rw [Measure.restrict_apply ((measurable_innerLabels hA).inter (measurable_valid a b)),
    Measure.restrict_apply hA]
  apply mul_le_mul_right
  apply mul_le_mul_right
  apply le_trans _ (outer_volume (A ∩ box a b))
  apply measure_mono
  exact fun p hp => ⟨innerLabels p, ⟨hp.1.1,hp.1.2.2⟩, outer_inner hp.1.2.1⟩

end UniqueCFT.Selection.Loop
end
