module

public import UniqueCFT.Lattice.Inner.Saturation.Restore
public import UniqueCFT.Selection.Loop.Shift

/-! Movement of the logarithmic center by a bounded amount. The
translation is allowed to depend on the lattice index. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Real Selection Selection.Loop Selection.FiniteArm
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {α a b A y : ℝ} {q : ℝ → ℝ → ℝ}
    {t u : ℕ → ℝ} {w : ℕ → ℝ → ℝ} {ε : ℕ → ℝ}

theorem shift_error (hα : 0 < α) {F : ℕ → ℝ → ℝ} (hm : ∀ j, Measurable (F j))
    (hi : ∀ j, Integrable (fun s => F j (t j+s)) (timeMeasure α))
    (ht : Tendsto (fun j => ∫ s, |F j (t j+s) - y| ∂timeMeasure α) atTop (𝓝 0))
    (hu : ∀ᶠ j in atTop, |u j| ≤ A) :
    Tendsto (fun j => ∫ s, |F j (t j + u j + s) - y| ∂timeMeasure α) atTop (𝓝 0) := by
  let := timeMeasure.probability hα
  have he := ht.const_mul (exp (α*A))
  rw [mul_zero] at he
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _) ?_ he
  filter_upwards [hu] with j hj
  let Y (t : ℝ) := |F j t - y|
  have hy : Weighted α Y (t j) :=
    (timeMeasure.integrable_iff hα (fun s => Y (t j+s))).mp
      (((hi j).sub (integrable_const y)).abs)
  have hh := hy.shift_le hα ((hm j).sub_const _).abs (fun _ => abs_nonneg _) hj
  rw [← timeMeasure.smooth hα,← timeMeasure.smooth hα] at hh
  exact hh

theorem Saturated.shift
    (h : Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j+s)) q)
    (hα : 0 < α) (hw : ∀ j, Mask (angleMask (w j)) (ε j))
    (hu : ∀ᶠ j in atTop, |u j| ≤ A) :
    Saturated (timeMeasure α) (fun j s => maskedArms ν (w j) (t j + u j + s)) q := by
  have hl (j) : ArmFamily (maskedArms ν (w j)) := by
    simpa only [zero_add] using maskedArms_family ν (hw j) 0
  have hi (j) := maskedSlope_integrable ν (hw j) hα (t j)
  have hf (j) := maskedArms_family ν (hw j) (t j)
  constructor
  · exact shift_error hα (F := fun j => maskedSlope ν (w j)) (fun j => (hl j).measurable_slope)
      hi h.slope hu
  · intro a ha
    exact shift_error hα (F := fun j s => armLimit (maskedArms ν (w j) s) a)
      (fun j => (hl j).measurable_limit ha)
      (fun j => (hf j).integrable_limit (hi j) ha) (h.excess a ha) hu
  · intro a b ha hb
    exact shift_error hα (F := fun j s => maskedArms ν (w j) s a b)
      (fun j => (hl j).measured a b ha hb)
      (fun j => (hf j).integrable_contact (hi j) ha hb) (h.contact a b ha hb) hu

/-- The full physical arm at a fixed relative length. -/
def fullArm (ν : CriticalState) (a t : ℝ) := excess (planeEntropy ν) (exp t) (a*exp t)

def fullContact (ν : CriticalState) (a b t : ℝ) :=
  contact (planeEntropy ν) (exp t) (b*exp t) (a*exp t)

theorem fullArm_eq (ν : CriticalState) (ha : 0 < a) (t : ℝ) :
    fullArm ν a t = a * latticeSecant ν a t :=
  (mul_div_cancel₀ _ ha.ne').symm

theorem measurable_fullArm (ν : CriticalState) (ha : 0 < a) : Measurable (fullArm ν a) := by
  rw [show fullArm ν a = fun t => a * latticeSecant ν a t from funext (fullArm_eq ν ha)]
  exact (latticeSecant.measurable ν ha.le).const_mul _

theorem integrable_fullArm (ν : CriticalState) (hα : 0 < α) (ha : 0 < a) (t : ℝ) :
    Integrable (fun s => fullArm ν a (t+s)) (timeMeasure α) := by
  simp_rw [fullArm_eq ν ha]
  exact ((timeMeasure.integrable_iff hα (fun s => latticeSecant ν a (t+s))).mpr
    (latticeSecant.weighted ν hα ha t)).const_mul _

theorem fullContact_defect (ν : CriticalState) (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    fullContact ν a b t = fullArm ν a t + fullArm ν b t - fullArm ν (a+b) t := by
  unfold fullContact fullArm
  rw [contact_eq_defect (planeEntropy_translation ν) _ (mul_pos hb (exp_pos t)).le
    (mul_pos ha (exp_pos t)).le,add_mul,add_comm (b*_),add_comm (excess _ _ (b*_))]

theorem measurable_fullContact (ν : CriticalState) (ha : 0 < a) (hb : 0 < b) :
    Measurable (fullContact ν a b) := by
  rw [show fullContact ν a b = _ from funext (fullContact_defect ν ha hb)]
  exact ((measurable_fullArm ν ha).add (measurable_fullArm ν hb)).sub
    (measurable_fullArm ν (add_pos ha hb))

theorem integrable_fullContact (ν : CriticalState) (hα : 0 < α) (ha : 0 < a) (hb : 0 < b)
    (t : ℝ) : Integrable (fun s => fullContact ν a b (t+s)) (timeMeasure α) := by
  simp_rw [fullContact_defect ν ha hb]
  exact ((integrable_fullArm ν hα ha t).add (integrable_fullArm ν hα hb t)).sub
    (integrable_fullArm ν hα (add_pos ha hb) t)

theorem Restored.shift (h : Restored ν α t q) (hα : 0 < α)
    (hu : ∀ᶠ j in atTop, |u j| ≤ A) :
    Restored ν α (fun j => t j + u j) q := by
  constructor
  · intro a ha
    exact shift_error hα (F := fun _ => fullArm ν a) (fun _ => measurable_fullArm ν ha)
      (fun j => integrable_fullArm ν hα ha (t j)) (h.excess a ha) hu
  · intro a b ha hb
    exact shift_error hα (F := fun _ => fullContact ν a b)
      (fun _ => measurable_fullContact ν ha hb)
      (fun j => integrable_fullContact ν hα ha hb (t j)) (h.contact a b ha hb) hu

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
