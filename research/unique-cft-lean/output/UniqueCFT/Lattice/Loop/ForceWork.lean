module

public import UniqueCFT.Lattice.Loop.ForceBand
public import UniqueCFT.Selection.PotentialWorkMoment
public import UniqueCFT.Selection.PotentialTransportCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The work of the two physical shoulders is measurable, nonnegative,
and integrable under each moving angular test. It dominates the active
wing used in the original loop. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open Entropy Entropy.Sweep Real Set MeasureTheory Filter QFTModel.Ising3D

variable (ν : CriticalState) {a b C η ε : ℝ} {P : AngularProfile}

def opposite (ε : ℝ) (z : MotionPoint) :=
  Shoulder.payment (planeEntropy ν) (exp z.2.2 * exp z.2.1.1)
    (exp z.2.2 * exp z.2.1.2) (ε * z.1)

def pairWork (ε : ℝ) (z : MotionPoint) := active ν ε z + opposite ν ε z

def forcePart (z : ℝ × ℝ) (β : ℝ) :=
  (exp z.1 + exp z.2) * planeForce ν (exp z.1) (exp z.2) β

theorem forcePart_bounds (hf : ForceControl (planeForce ν) η C) (hab : a < b) :
    AngularBounds (forcePart ν) a b η (C * (1 + log (2 + 2 * exp b)) ^ 2) 2 := by
  refine ⟨hab,hf.positive,mul_nonneg hf.constant (sq_nonneg _),?_,?_,?_⟩
  · have hm := hf.measurable.comp (show Measurable
        (fun z : (ℝ × ℝ) × ℝ => ((exp z.1.1,exp z.1.2),z.2)) by fun_prop)
    exact ((measurable_exp.comp measurable_fst.fst).add
      (measurable_exp.comp measurable_fst.snd)).mul hm
  · refine Eventually.of_forall fun z u hu v hv huv => ?_
    exact mul_le_mul_of_nonneg_left (hf.mono _ _ (exp_pos _) (exp_pos _) hu hv huv)
      (add_pos (exp_pos _) (exp_pos _)).le
  · have hm : ∀ᵐ z ∂radiusLaw a b, z.1.1 ∈ Ioo a b ∧ z.1.2 ∈ Ioo a b :=
      Measure.quasiMeasurePreserving_fst.ae (labelSquare.interior a b)
    filter_upwards [hm] with z hz β hb
    have h₁ := exp_pos (z.2 + z.1.1)
    have h₂ := exp_pos (z.2 + z.1.2)
    have hn : 0 ≤ 1 + log (2 + exp (z.2 + z.1.1) + exp (z.2 + z.1.2)) :=
      add_nonneg zero_le_one (log_nonneg (by linarith only [h₁,h₂]))
    have hl := pow_le_pow_left₀ hn (log_size hz.1.2.le hz.2.2.le z.2) 2
    rw [mul_pow] at hl
    simp only [forcePart,logRadii]
    rw [abs_of_nonneg (mul_nonneg (add_pos h₁ h₂).le (hf.nonneg _ _ h₁ h₂ β hb)),mul_assoc C]
    exact (hf.upper _ _ h₁ h₂ β hb).trans (mul_le_mul_of_nonneg_left hl hf.constant)

theorem pairWork_measurable (ε : ℝ) : Measurable (pairWork ν ε) := by
  have h₁ : Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.1) := by fun_prop
  have h₂ : Measurable (fun z : MotionPoint => exp z.2.2 * exp z.2.1.2) := by fun_prop
  have hh : Measurable (fun z : MotionPoint => ε * z.1) := measurable_const.mul measurable_fst
  exact (Shoulder.measurable_payment _ h₂ h₁ hh).add (Shoulder.measurable_payment _ h₁ h₂ hh)

private theorem positive_payment {x y β : ℝ} (hx : 0 < x) (hb : β ∈ Ioo 0 π) :
    0 ≤ Shoulder.payment (planeEntropy ν) x y β := by
  have h := (Shoulder.wedge (planeStripEntropy ν) zero_lt_one hx y hb.1 hb.2).work_nonneg
  have he := Shoulder.tail_payment (planeStripEntropy ν) zero_lt_one hx y hb.1 hb.2
  rw [one_mul, one_mul] at he
  rw [← he]
  exact div_nonneg h hb.1.le

theorem pairWork_control (g : Shoulder.Balance (planeEntropy ν) η) (hη : η ≤ π / 2)
    (hε : ε ∈ Ioc 0 η) (a b : ℝ) :
    ∀ᵐ z ∂motionLaw a b, 0 ≤ active ν ε z ∧ active ν ε z ≤ pairWork ν ε z ∧
      pairWork ν ε z ≤ 2 * forcePart ν (logRadii z.2) (ε * z.1) := by
  filter_upwards [motionLaw.angle a b] with z hz
  have hb : ε * z.1 ∈ Ioc 0 η :=
    ⟨mul_pos hε.1 hz.1,(mul_le_of_le_one_right hε.1.le hz.2).trans hε.2⟩
  have hp : ε * z.1 ∈ Ioo 0 π := ⟨hb.1,hb.2.trans_lt g.angle⟩
  have hx := mul_pos (exp_pos z.2.2) (exp_pos z.2.1.1)
  have hy := mul_pos (exp_pos z.2.2) (exp_pos z.2.1.2)
  refine ⟨positive_payment ν hy hp, le_add_of_nonneg_right (positive_payment ν hx hp), ?_⟩
  have h₁ := Shoulder.payment_bound (planeStripEntropy ν) g hy hx hb (hb.2.trans hη)
  have h₂ := Shoulder.payment_bound (planeStripEntropy ν) g hx hy hb (hb.2.trans hη)
  rw [g.symmetric hy hx hb,add_comm] at h₁
  simp only [pairWork,active,opposite,forcePart,logRadii,exp_add,two_mul,planeForce]
  exact add_le_add ((le_abs_self _).trans h₁) ((le_abs_self _).trans h₂)

theorem pairWork_integrable (hf : ForceControl (planeForce ν) P.η C)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    Integrable (workWeight P.α P.p t (pairWork ν ε)) (motionLaw P.a P.b) := by
  have hi := (forcePart_bounds ν hf P.bounds.width).angular_integrable P.kernel hε t
    (workDensity.integrable P.density.pos)
  have hm : Measurable (workWeight P.α P.p t (pairWork ν ε)) :=
    ((workDensity.measurable P.p).comp measurable_fst).mul
      (((continuous_timeKernel _).measurable.comp
        (measurable_snd.snd.sub measurable_const)).mul (pairWork_measurable ν ε))
  apply (hi.abs.const_mul 2).mono' hm.aestronglyMeasurable
  filter_upwards [pairWork_control ν g hη hε P.a P.b] with z hz
  have hp := hz.1.trans hz.2.1
  have hf' := (mul_le_mul_of_nonneg_left hz.2.2
    (mul_nonneg (abs_nonneg (workDensity P.p z.1)) (abs_nonneg (timeKernel P.α (z.2.2 - t)))))
  simp only [workWeight,Real.norm_eq_abs,abs_mul,abs_of_nonneg hp]
  have hh := mul_le_mul_of_nonneg_left (le_abs_self (forcePart ν (logRadii z.2) (ε * z.1)))
    (mul_nonneg (abs_nonneg (workDensity P.p z.1)) (abs_nonneg (timeKernel P.α (z.2.2 - t))))
  linarith only [hf',hh]

end UniqueCFT.Selection.Loop
end
