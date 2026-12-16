module

public import UniqueCFT.Lattice.Loop.ForceWork
public import UniqueCFT.Selection.PotentialPair
public import UniqueCFT.Selection.PotentialPenalty

/-! A dyadic change of the actual angular potential. The residual is
clipped below at zero, so its weighted integrability does not require
a growth bound on the separate isolated pressures. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep WingMotion

variable (ν : CriticalState) (P : AngularProfile) {C ε : ℝ}

def paid (ε : ℝ) (z : MotionPoint) := multiplier P.a P.b * pairWork ν ε z

def residual (ε : ℝ) (z : MotionPoint) :=
  max 0 (angleJump (P.U (logRadii z.2)) (ε * z.1) - 8 * paid ν P ε z)

def isolatedCost (ε : ℝ) (z : MotionPoint) :=
  multiplier P.a P.b *
    (discrepancy (planeEntropy ν) (exp z.2.2 * exp z.2.1.1) (ε * z.1) +
      discrepancy (planeEntropy ν) (exp z.2.2 * exp z.2.1.2) (ε * z.1))

theorem residual_measurable (ε : ℝ) : Measurable (residual ν P ε) := by
  have hm : Measurable (fun z : MotionPoint => ε * z.1) :=
    measurable_const.mul measurable_fst
  have h₁ : Measurable (fun z : MotionPoint => logRadii z.2) :=
    measurable_logRadii.comp measurable_snd
  have hu := P.bounds.measurable
  exact measurable_const.max (((hu.comp (h₁.prodMk hm)).sub
    (hu.comp (h₁.prodMk (hm.div_const 2)))).sub
      (measurable_const.mul (measurable_const.mul (pairWork_measurable ν ε))))

theorem jump_le (ε : ℝ) (z : MotionPoint) :
    angleJump (P.U (logRadii z.2)) (ε * z.1) ≤ 8 * paid ν P ε z + residual ν P ε z := by
  unfold residual
  linarith only [le_max_right (0 : ℝ) (angleJump (P.U (logRadii z.2)) (ε * z.1) -
    8 * paid ν P ε z)]

theorem residual_le (g : Shoulder.Balance (planeEntropy ν) P.η)
    (hP : P.U = loopProfile (planeEntropy ν) (planeForce ν)) (hε : ε ∈ Ioc 0 P.η) :
    ∀ᵐ z ∂motionLaw P.a P.b, residual ν P ε z ≤ isolatedCost ν P ε z := by
  have hm : ∀ᵐ z ∂radiusLaw P.a P.b, z.1.1 ∈ Ioo P.a P.b ∧ z.1.2 ∈ Ioo P.a P.b :=
    Measure.quasiMeasurePreserving_fst.ae (labelSquare.interior P.a P.b)
  filter_upwards [motionLaw.angle P.a P.b,Measure.quasiMeasurePreserving_snd.ae hm] with z hz hu
  have hb : ε * z.1 ∈ Ioc 0 P.η :=
    ⟨mul_pos hε.1 hz.1,(mul_le_of_le_one_right hε.1.le hz.2).trans hε.2⟩
  have hp := hb.2.trans_lt g.angle
  have h := planeStripEntropy ν
  apply max_le
  · exact mul_nonneg (multiplier_pos _ _).le
      (add_nonneg (discrepancy_nonneg h (mul_pos (exp_pos _) (exp_pos _)) hb.1 hp)
        (discrepancy_nonneg h (mul_pos (exp_pos _) (exp_pos _)) hb.1 hp))
  rw [sub_le_iff_le_add,add_comm,hP]
  exact profile_bound h g hu.1 hu.2 z.2.2 hb

theorem paid_integrable (hf : ForceControl (planeForce ν) P.η C)
    (g : Shoulder.Balance (planeEntropy ν) P.η) (hη : P.η ≤ π / 2)
    (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    Integrable (workWeight P.α P.p t (paid ν P ε)) (motionLaw P.a P.b) := by
  apply ((pairWork_integrable ν hf g hη hε t).const_mul (multiplier P.a P.b)).congr
  refine Eventually.of_forall fun z => ?_
  unfold workWeight paid
  ring

theorem paid_average (ε t : ℝ) :
    workAverage P.α P.a P.b P.p t (paid ν P ε) =
      multiplier P.a P.b * workAverage P.α P.a P.b P.p t (pairWork ν ε) := by
  unfold workAverage
  rw [← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun z => ?_
  unfold workWeight paid
  ring

theorem residual_integrable (g : Shoulder.Balance (planeEntropy ν) P.η)
    (hη : P.η ≤ π / 2) (hε : ε ∈ Ioc 0 P.η) (t : ℝ) :
    Integrable (workWeight P.α P.p t (residual ν P ε)) (motionLaw P.a P.b) := by
  have hi := P.bounds.jump_integrable P.kernel P.density.pos hε t
  have hm : Measurable (workWeight P.α P.p t (residual ν P ε)) :=
    ((workDensity.measurable P.p).comp measurable_fst).mul
      (((continuous_timeKernel _).measurable.comp
        (measurable_snd.snd.sub measurable_const)).mul (residual_measurable ν P ε))
  apply hi.mono hm.aestronglyMeasurable
  filter_upwards [pairWork_control ν g hη hε P.a P.b] with z hz
  have hn : 0 ≤ paid ν P ε z :=
    mul_nonneg (multiplier_pos _ _).le (hz.1.trans hz.2.1)
  simp only [workWeight,Real.norm_eq_abs,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  rw [residual,abs_of_nonneg (le_max_left _ _)]
  exact max_le (abs_nonneg _) ((sub_le_self _ (by positivity)).trans (le_abs_self _))

end UniqueCFT.Selection.Loop
end
