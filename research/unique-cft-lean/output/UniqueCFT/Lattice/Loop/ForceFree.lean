module

public import UniqueCFT.Lattice.Loop.ForceRetain
public import UniqueCFT.Lattice.Loop.ForceSolo
public import UniqueCFT.Lattice.Loop.Retained
public import UniqueCFT.Selection.PotentialFilletSlope
import Mathlib.Tactic.Linarith

/-! A smoothed lower estimate for the free part of the radius
variation at one angle. No time growth assumption is needed for the
deficit separately. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Shoulder
open WingMotion FiniteArm

variable (ν : CriticalState) {α β : ℝ}

theorem free_bounds (hα : 0 < α) (hb : β ∈ Ioc 0 1) (hp : β < π) (t : ℝ)
    (hi : Weighted α (fun s => soloError (planeEntropy ν) (exp s) β) t) :
    Weighted α (freeSlope (planeEntropy ν) β) t ∧
    tailMean ν α β t - (1+β) * pairReading ν α t -
      4 * smooth α (fun s => soloError (planeEntropy ν) (exp s) β) t ≤
        smooth α (freeSlope (planeEntropy ν) β) t ∧
    smooth α (freeSlope (planeEntropy ν) β) t ≤ 2 * smooth α (straightLog (planeEntropy ν)) t := by
  have hs := planeStripEntropy ν
  have he := planeExteriorDecay ν
  have hf := planeEntropy_horizontalFlip ν
  obtain ⟨_,_,hx⟩ := planePairLog_bounds ν
  obtain ⟨ht,ht'⟩ := tailMean_eq ν hα hb.1 t
  have hu : Weighted α (pairLog (planeEntropy ν)) t :=
    (timeMeasure.integrable_iff hα _).mp (pair_integrable ν hα t)
  have hu' := Integrable.const_mul hu (1+β)
  have hi' := Integrable.const_mul hi 4
  have hl := Integrable.sub' (Integrable.sub' ht hu') hi'
  have hg := Integrable.const_mul ((planeStraightSmooth ν hα).1 t) 2
  let f := fun v => timeKernel α v * freeSlope (planeEntropy ν) β (t+v)
  have hm : Measurable f := (measurable_kernel α).mul
    (freeSlope_measurable hs measurable_const (measurable_const.add measurable_id))
  have h₁ (v : ℝ) :
      timeKernel α v * straightTail ν β (t+v) -
        (1+β) * (timeKernel α v * pairLog (planeEntropy ν) (t+v)) -
        4 * (timeKernel α v * soloError (planeEntropy ν) (exp (t+v)) β) ≤ f v := by
    have hd := freeSlope_lower hs hf he hb (hx (t+v)).1
    rw [sweepError,log_exp] at hd
    unfold f straightTail
    linarith only [mul_le_mul_of_nonneg_left hd (timeKernel_nonneg hα v)]
  have h₂ (v : ℝ) : f v ≤ 2 * (timeKernel α v * straightLog (planeEntropy ν) (t+v)) :=
    (mul_le_mul_of_nonneg_left (freeSlope_upper hs he hb hp (hx _).1)
      (timeKernel_nonneg hα v)).trans_eq (mul_left_comm _ _ _)
  have hj := between_integrable hl hg hm (.of_forall h₁) (.of_forall h₂)
  refine ⟨hj,?_,?_⟩
  · have hw := integral_mono hl hj h₁
    rw [integral_sub (Integrable.sub' ht hu') hi',integral_sub ht hu',
      integral_const_mul,integral_const_mul] at hw
    rw [ht']
    exact hw
  have hw := integral_mono hj hg h₂
  rw [integral_const_mul] at hw
  exact hw

end UniqueCFT.Selection.Loop
end
