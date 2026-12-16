module

public import UniqueCFT.Lattice.Loop.ForceBox
public import UniqueCFT.Selection.PotentialBox
import Mathlib.Tactic.Ring

/-! Evaluate the endpoint and both parts of the radial slope under
the joint law of the aperture fraction and the time displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep WingMotion

variable (ν : CriticalState)

def boxSample (α p ε t x y : ℝ) (z : ℝ × ℝ) :=
  boxWeight α p z * filletBox ν (ε*z.1) (t+z.2+x) (t+z.2+y)

def paySample (α p ε t x y : ℝ) (z : ℝ × ℝ) :=
  boxWeight α p z * filletPay ν (ε*z.1) (t+z.2+x) (t+z.2+y)

def slopeSample (α p ε t y : ℝ) (z : ℝ × ℝ) (x : ℝ) :=
  boxWeight α p z * filletSlope ν (ε*z.1) (t+z.2+x) (t+z.2+y)

def paidSlope (α p ε t x y : ℝ) :=
  π/2 * freeMean ν α p ε (t+x) + π * wingMean α p t (opposite ν ε) (x,y)

variable {ν} {α p F η ε a b x y : ℝ}
    (hf : ForceControl (planeForce ν) η F)
    (g : Shoulder.Balance (planeEntropy ν) η)
    (hη : η ≤ π/2) (hα : 0 < α) (hp : 0 < p) (hp' : p < 1) (he : ε ∈ Ioc 0 η)

include hf hα hp he in
theorem boxSample.integrable (t x y : ℝ) :
    Integrable (boxSample ν α p ε t x y) boxLaw := by
  obtain ⟨K,U,hs⟩ := planeLogEstimate ν
  let b := max (t+x) (t+y)
  apply boxWeight.polynomial (C := profileWeight (planeEntropy ν) K U F b) hα hp
  · exact filletBox_measurable hf (measurable_const.mul measurable_fst)
      ((measurable_const.add measurable_snd).add measurable_const)
      ((measurable_const.add measurable_snd).add measurable_const)
  intro z hz
  rw [show t+z.2+x = z.2+(t+x) by ring,show t+z.2+y = z.2+(t+y) by ring]
  exact filletBox_bound hf hs (box_scaled he hz) (le_max_left _ _) (le_max_right _ _) _

include hf hα hp hp' he in
theorem boxSample.integral (t x y : ℝ) :
    (∫ z, boxSample ν α p ε t x y z ∂boxLaw) =
      radiusAverage α (angularAt (powerDensity p) (physicalAngle ν) ε) t (x,y) := by
  rw [radiusAverage,←integral_add_left_eq_self _ t,
    integral_prod_symm _ (boxSample.integrable hf hα hp he t x y)]
  refine integral_congr_ae (.of_forall fun v => ?_)
  dsimp only [boxSample,boxWeight]
  rw [box_mixture hf hp hp' he,show t-(t+v) = -v by ring,timeKernel_neg,
    ←integral_const_mul]
  exact integral_congr_ae (.of_forall fun _ => by ring)

include hf g hη hα hp he in
theorem paySample.integrable (t x y : ℝ) :
    Integrable (paySample ν α p ε t x y) boxLaw := by
  let b := max (t+x) (t+y)
  apply boxWeight.polynomial (C := F * (1+log (2+2*exp b))^2) hα hp
  · exact filletPay_measurable ν (measurable_const.mul measurable_fst)
      ((measurable_const.add measurable_snd).add measurable_const)
      ((measurable_const.add measurable_snd).add measurable_const)
  intro z hz
  rw [show t+z.2+x = z.2+(t+x) by ring,show t+z.2+y = z.2+(t+y) by ring]
  exact filletPay_bound hf g hη (box_scaled he hz) (le_max_left _ _) (le_max_right _ _) _

theorem paySample.integral {t : ℝ} (hi : Integrable (paySample ν α p ε t x y) boxLaw) :
    (∫ z, paySample ν α p ε t x y z ∂boxLaw) = wingMean α p t (opposite ν ε) (x,y) := by
  rw [wingMean,←integral_add_left_eq_self _ t,integral_prod_symm _ hi]
  simp only [paySample,boxWeight,workWeight,opposite,filletPay,add_sub_cancel_left,
    exp_add,mul_assoc]

theorem slopeSample.measurable (ν : CriticalState) (α p ε t y : ℝ) :
    Measurable (Function.uncurry (slopeSample ν α p ε t y)) :=
  ((boxWeight.measurable _ _).comp measurable_fst).mul
    (filletSlope_measurable ν (measurable_const.mul measurable_fst.fst)
      ((measurable_const.add measurable_fst.snd).add measurable_snd)
      ((measurable_const.add measurable_fst.snd).add measurable_const))

theorem slopeSample.integral {t : ℝ}
    (hi : Integrable (fun z => slopeSample ν α p ε t y z x) boxLaw)
    (hj : Integrable (paySample ν α p ε t x y) boxLaw) :
    (∫ z, slopeSample ν α p ε t y z x ∂boxLaw) = paidSlope ν α p ε t x y := by
  rw [paidSlope,←paySample.integral hj,←integral_const_mul,←sub_eq_iff_eq_add,
    ←integral_sub hi (hj.const_mul π),integral_prod _ (hi.sub' (hj.const_mul π)),freeMean,
    ←integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [smooth,←integral_const_mul]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp only [slopeSample,paySample,filletSlope,boxWeight,add_right_comm t v x]
  ring

end UniqueCFT.Selection.Loop
end
