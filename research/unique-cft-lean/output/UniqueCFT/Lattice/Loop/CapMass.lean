module

public import UniqueCFT.Lattice.Loop.ForceCap
public import UniqueCFT.Selection.Loop.CapControl

/-! The small-angle remainder of the straight profile at one radius.
Integrating a two-aperture comparison controls its smoothed mass by
a difference of the retained readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Inner FiniteArm

variable (ν : CriticalState) {p C η ε δ α : ℝ}

def capMass (p ε t : ℝ) :=
  ∫ θ in Ioo 0 (π/2), capWeight p ε θ * fullProfile (planeEntropy ν) (exp t) θ

theorem capMass_integrable (hp : 0 < p) (he : 0 < ε) (t : ℝ) :
    IntegrableOn (fun θ => capWeight p ε θ * fullProfile (planeEntropy ν) (exp t) θ)
      (Ioo 0 (π/2)) := by
  have hi : IntegrableOn (fullProfile (planeEntropy ν) (exp t)) (Ioo 0 (π/2)) := by
    simpa only [one_mul] using integrable_fullProfile (planeEntropy_siteBound ν) unitMask (exp t)
  have hm : Measurable (capWeight p ε) :=
    ((measurable_id.div_const _).pow_const _).min (measurable_const.div measurable_id)
  apply hi.bdd_mul hm.aestronglyMeasurable (c := 1)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  rw [Real.norm_of_nonneg (capWeight.nonneg p he hθ.1)]
  rcases le_total θ ε with h | h
  · exact (min_le_left _ _).trans
      (rpow_le_one (div_pos hθ.1 he).le ((div_le_one he).mpr h) hp.le)
  exact (min_le_right _ _).trans ((div_le_one hθ.1).mpr h)

theorem capMass_weighted (hα : 0 < α) (hp : 0 < p) (he : 0 < ε) (t : ℝ) :
    Weighted α (capMass ν p ε) t := by
  have hi := (capMean_integrable ν hα hp he t).integral_prod_left
  simpa only [Weighted, capSignal, mul_left_comm (capWeight p ε _) (timeKernel α _),
    integral_const_mul, capMass] using hi

theorem capMass_bound (hr : Reserve p C η) (hp : p ≤ 1)
    (he : ε ∈ Ioc 0 η) (hd : δ ∈ Ioc 0 η) (hed : ε ≤ δ) (t : ℝ) :
    capMass ν p ε t ≤ 2 * (cutSlope ν (retainedMask p C ε) t -
      cutSlope ν (retainedMask p C δ) t) + 4 * (ε/δ)^p * cutSlope ν (retainedMask p C ε) t := by
  have hi := integrable_fullProfile (planeEntropy_siteBound ν) (hr.retained he).valid (exp t)
  have hj := integrable_fullProfile (planeEntropy_siteBound ν) (hr.retained hd).valid (exp t)
  rw [capMass, retainedSlope_profile ν hr he, retainedSlope_profile ν hr hd,
    ← integral_sub hi hj, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((Integrable.sub' hi hj).const_mul 2) (hi.const_mul (4*(ε/δ)^p))]
  apply integral_mono_ae (capMass_integrable ν hr.power he.1 t)
    (((Integrable.sub' hi hj).const_mul 2).add (hi.const_mul (4*(ε/δ)^p)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have h := cap_comparison hr.power hp he.1 hed hθ.1 (hr.bounds he).1
    (hr.bounds he).2 (reserve_mono _ hr.constant he.1 hed)
    ((hr.bounds hd).2.trans (by norm_num))
  apply (mul_le_mul_of_nonneg_right h (fullProfile_nonneg ν (exp_pos t) hθ)).trans_eq
  simp only [Pi.add_apply]
  ring

theorem capMean_bound (hα : 0 < α) (hr : Reserve p C η) (hp : p ≤ 1)
    (he : ε ∈ Ioc 0 η) (hd : δ ∈ Ioc 0 η) (hed : ε ≤ δ) (t : ℝ) :
    capMean ν α p ε t ≤ 2 * (retainedReading ν α p C ε t -
      retainedReading ν α p C δ t) + 4 * (ε/δ)^p * retainedReading ν α p C ε t := by
  have hi := (hr.retained he).slope_weighted ν hα t
  have hj := (hr.retained hd).slope_weighted ν hα t
  have hm := (capMass_weighted ν hα hr.power he.1 t)
  rw [capMean_eq ν hα hr.power he.1]
  unfold retainedReading cutReading smooth
  rw [← integral_sub hi hj, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((Integrable.sub' hi hj).const_mul 2) (Integrable.const_mul hi (4*(ε/δ)^p))]
  apply integral_mono hm
    (((Integrable.sub' hi hj).const_mul 2).add (Integrable.const_mul hi (4*(ε/δ)^p)))
  intro v
  apply (mul_le_mul_of_nonneg_left (capMass_bound ν hr hp he hd hed (t+v))
    (timeKernel_nonneg hα v)).trans_eq
  simp only [Pi.add_apply]
  ring

end UniqueCFT.Selection.Loop
end
