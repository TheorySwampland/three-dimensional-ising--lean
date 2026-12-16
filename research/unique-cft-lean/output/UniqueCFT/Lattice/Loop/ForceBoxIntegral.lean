module

public import UniqueCFT.Lattice.Loop.ForceBoxSample
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integrate the signed radius variation against both smoothing variables
at once. No lower bound for the free part of the derivative is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Filter Real QFTModel.Ising3D Entropy.Sweep WingMotion

variable {ν : CriticalState} {α p F η ε a b x y : ℝ}
    (h : FilletVariation ν η)
    (hf : ForceControl (planeForce ν) η F)
    (g : Shoulder.Balance (planeEntropy ν) η)
    (hη : η ≤ π/2) (hs : η ≤ 1) (hα : 0 < α) (hp : 0 < p) (hp' : p < 1)
    (he : ε ∈ Ioc 0 η)

include h in
theorem FilletVariation.shift {β : ℝ} (hβ : β ∈ Ioc 0 η) (hab : a ≤ b) (v y : ℝ) :
    IntegrableOn (fun x => filletSlope ν β (v+x) (v+y)) (Ioc a b) ∧
    filletBox ν β (v+b) (v+y) - filletBox ν β (v+a) (v+y) =
      ∫ x in Ioc a b, filletSlope ν β (v+x) (v+y) := by
  have hab' := add_le_add_right hab v
  obtain ⟨hi,hh⟩ := h _ hβ _ _ (v+y) hab'
  rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le hab'] at hi
  rw [←intervalIntegrable_iff_integrableOn_Ioc_of_le hab,
    ←intervalIntegral.integral_of_le hab,intervalIntegral.integral_comp_add_left
      (f := fun x => filletSlope ν β x (v+y)),intervalIntegral.integral_of_le hab']
  exact ⟨by simpa only [add_sub_cancel_left] using hi.comp_add_left v,hh⟩

include hf g hη hα hp he in
theorem paySample.joint (t y a b : ℝ) :
    Integrable (Function.uncurry (fun z x => paySample ν α p ε t x y z))
      (boxLaw.prod (volume.restrict (Ioc a b))) := by
  let B := max (t+b) (t+y)
  let C := F * (1+log (2+2*exp B))^2
  have hi : Integrable (workDensity p) angleVolume := workDensity.finite hp
  have hj := (hi.abs.mul_prod ((weightedKernel_integrable hα 2).const_mul C)).comp_fst (volume.restrict (Ioc a b))
  have hm : Measurable (Function.uncurry (fun z x => paySample ν α p ε t x y z)) :=
    ((boxWeight.measurable _ _).comp measurable_fst).mul
      (filletPay_measurable ν (measurable_const.mul measurable_fst.fst)
        ((measurable_const.add measurable_fst.snd).add measurable_snd)
        ((measurable_const.add measurable_fst.snd).add measurable_const))
  apply hj.mono' hm.aestronglyMeasurable
  have hh : ∀ᵐ x ∂volume.restrict (Ioc a b), x ∈ Ioc a b := ae_restrict_mem measurableSet_Ioc
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae boxLaw.angle,
    Measure.quasiMeasurePreserving_snd.ae hh] with z hz hx
  have hu := filletPay_bound hf g hη (box_scaled he hz)
    ((add_le_add_right hx.2 t).trans (le_max_left (t+b) (t+y))) (le_max_right (t+b) (t+y)) z.1.2
  rw [show z.1.2 + (t + z.2) = t + z.1.2 + z.2 by ring,
    show z.1.2 + (t+y) = t + z.1.2 + y by ring] at hu
  simp only [Function.uncurry,paySample,boxWeight,Real.norm_eq_abs,abs_mul,
    abs_of_nonneg (timeKernel_nonneg hα _)]
  refine (mul_le_mul_of_nonneg_left hu (mul_nonneg (abs_nonneg _) (timeKernel_nonneg hα _))).trans_eq ?_
  unfold C B weightedKernel
  ring

include h hf g hη hs hα hp hp' he in
theorem FilletVariation.joint (t y : ℝ) (hab : a ≤ b) :
    Integrable (Function.uncurry (slopeSample ν α p ε t y))
      (boxLaw.prod (volume.restrict (Ioc a b))) ∧
    (∫ z, boxSample ν α p ε t b y z ∂boxLaw) - (∫ z, boxSample ν α p ε t a y z ∂boxLaw) =
      ∫ x in Ioc a b, ∫ z, slopeSample ν α p ε t y z x ∂boxLaw := by
  have hP := planeStripEntropy ν
  let F₁ (z : ℝ × ℝ) (x : ℝ) := boxWeight α p z * straightLog (planeEntropy ν) (t+z.2+x)
  let F₂ (z : ℝ × ℝ) (x : ℝ) := paySample ν α p ε t x y z
  let U (z : ℝ × ℝ) (x : ℝ) := π * F₁ z x + π * F₂ z x
  have hi : Integrable (Function.uncurry U) (boxLaw.prod (volume.restrict (Ioc a b))) :=
    ((boxWeight.integrable_joint hα hp ((planeStraightSmooth ν hα).1 t)
      hP.measurable_straight hP.straight_nonneg a b).const_mul π).add
      ((paySample.joint hf g hη hα hp he t y a b).const_mul π)
  have hm : ∀ᵐ z ∂boxLaw, IntegrableOn (slopeSample ν α p ε t y z) (Ioc a b) ∧
      boxSample ν α p ε t b y z - boxSample ν α p ε t a y z =
        (∫ x in Ioc a b, slopeSample ν α p ε t y z x) ∧
      ∀ᵐ x ∂volume.restrict (Ioc a b), slopeSample ν α p ε t y z x ≤ U z x := by
    filter_upwards [boxLaw.angle] with z hz
    have hb := box_scaled he hz
    obtain ⟨hu,hh⟩ := h.shift hb hab (t+z.2) y
    refine ⟨hu.const_mul _,?_,.of_forall fun x => ?_⟩
    · rw [boxSample,boxSample,←mul_sub,hh,←integral_const_mul]
      rfl
    obtain ⟨_,_,hx⟩ := planePairLog_bounds ν
    have hd := freeSlope_upper hP (planeExteriorDecay ν) ⟨hb.1,hb.2.trans hs⟩
      (hb.2.trans_lt g.angle) (hx (t+z.2+x)).1
    unfold U F₁ F₂ slopeSample filletSlope paySample
    linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg pi_pos.le
      (boxWeight.nonneg hα hp hp' hz))]
  have h₁ := boxSample.integrable hf hα hp he t a y
  have h₂ := boxSample.integrable hf hα hp he t b y
  have h₃ := slopeSample.measurable ν α p ε t y
  exact ⟨primitive_integrable h₁ h₂ h₃ hi hm,(primitive_integral h₁ h₂ h₃ hi hm).2⟩

include h hf g hη hs hα hp hp' he in
theorem FilletVariation.primitive (t y : ℝ) (hab : a ≤ b) :
    IntegrableOn (fun x => paidSlope ν α p ε t x y) (Ioc a b) ∧
    radiusAverage α (angularAt (powerDensity p) (physicalAngle ν) ε) t (b,y) -
      radiusAverage α (angularAt (powerDensity p) (physicalAngle ν) ε) t (a,y) =
        ∫ x in Ioc a b, paidSlope ν α p ε t x y := by
  obtain ⟨hi,hh⟩ := h.joint hf g hη hs hα hp hp' he t y hab
  have hu : (fun x => ∫ z, slopeSample ν α p ε t y z x ∂boxLaw) =ᵐ[volume.restrict (Ioc a b)]
      (fun x => paidSlope ν α p ε t x y) := by
    filter_upwards [hi.prod_left_ae] with x hx
    exact slopeSample.integral hx (paySample.integrable hf g hη hα hp he t x y)
  rw [boxSample.integral hf hα hp hp' he,boxSample.integral hf hα hp hp' he] at hh
  exact ⟨hi.integral_prod_right.congr hu,hh.trans (integral_congr_ae hu)⟩

end UniqueCFT.Selection.Loop
end
