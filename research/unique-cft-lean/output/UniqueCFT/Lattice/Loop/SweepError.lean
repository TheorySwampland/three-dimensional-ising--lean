module

public import UniqueCFT.Lattice.Loop.Retained

/-! Replacing the hard angular lower bound by the retained mask costs
at most eight times the cap charge. The estimate is pointwise in the
logarithmic radius and uniform over the entire physical angle band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Inner
open Entropy.Sweep.Shoulder FiniteArm

variable (ν : CriticalState) {p C η ε β : ℝ} {P : AngularProfile}

theorem sweepError_bound (hr : Reserve p C η) (hp : p ≤ 1)
    (he : ε ∈ Ioc 0 η) (hb : β ∈ Icc (ε/4) (ε/3)) (t : ℝ) :
    |sweepError (planeEntropy ν) (exp t) β| ≤
      8 * capMass ν p ε t + |slopeGap ν p C ε t| := by
  let F := fullProfile (planeEntropy ν) (exp t)
  let G := fun θ => retainedCut p ε (reserve p C ε) θ * F θ
  let U := Ioo 0 (π/2)
  have hi : IntegrableOn F U := by
    simpa only [one_mul] using integrable_fullProfile (planeEntropy_siteBound ν) unitMask (exp t)
  have hj : IntegrableOn G U :=
    integrable_fullProfile (planeEntropy_siteBound ν) (hr.retained he).valid (exp t)
  have hk := capMass_integrable ν hr.power he.1 t
  have hh : (∫ θ in Ioo (β/2) (π/2), F θ) = ∫ θ in U, (Ioi (β/2)).indicator F θ := by
    rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi]
    have hu : Ioi (β/2) ∩ U = Ioo (β/2) (π/2) := by
      ext θ
      simp only [U,mem_inter_iff,mem_Ioi,mem_Ioo]
      constructor
      · exact fun h => ⟨h.1,h.2.2⟩
      exact fun h => ⟨h.1,by linarith only [he.1,hb.1,h.1],h.2⟩
    rw [hu]
  rw [sweepError, log_exp]
  apply (abs_sub_le _ (cutSlope ν (retainedMask p C ε) t) _).trans
  refine add_le_add ?_ le_rfl
  rw [retainedSlope_profile ν hr he]
  change |(∫ θ in Ioo (β/2) (π/2), F θ) - ∫ θ in U, G θ| ≤
    8 * ∫ θ in U, capWeight p ε θ * F θ
  rw [hh, ← integral_sub (hi.indicator measurableSet_Ioi) hj,
    ← integral_const_mul, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (hk.const_mul 8)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  have hx : (Ioi (β/2)).indicator F θ = (if β/2 < θ then 1 else 0) * F θ := by
    simp only [Set.indicator,mem_Ioi,ite_mul,one_mul,zero_mul]
  rw [Real.norm_eq_abs, hx]
  unfold G
  rw [← sub_mul,abs_mul,abs_of_nonneg (show 0 ≤ F θ from fullProfile_nonneg ν (exp_pos _) hθ),
    ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (sharp_comparison hr.power hp he.1 hb hθ.1 (hr.bounds he).1
      ((hr.bounds he).2.trans (by norm_num))) (fullProfile_nonneg ν (exp_pos _) hθ)

theorem sweepError_band (hr : Reserve P.p C P.η) (hp : P.p ≤ 1)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (hb : β ∈ Icc (P.scale ij.1/4) (P.scale ij.1/3)) :
    Weighted P.α (fun s => |sweepError (planeEntropy ν) (exp s) β|) (t ij.2) ∧
    smooth P.α (fun s => |sweepError (planeEntropy ν) (exp s) β|) (t ij.2) ≤
      8 * capMean ν P.α P.p (P.scale ij.1) (t ij.2) + slopeError ν P C t ij := by
  have he := P.admissible ij.1
  have hi := (timeMeasure.integrable_iff P.kernel _).mpr
    (capMass_weighted ν P.kernel hr.power he.1 (t ij.2))
  have hj := (slopeGap_integrable ν hr ij.1 (t ij.2)).abs
  have hh := (hi.const_mul 8).add hj
  have hm : Measurable (fun s => |sweepError (planeEntropy ν) (exp (t ij.2+s)) β|) :=
    continuous_abs.measurable.comp (measurable_sweepError (planeStripEntropy ν)
      (measurable_exp.comp (measurable_const.add measurable_id')) measurable_const)
  have hu : Integrable (fun s => |sweepError (planeEntropy ν) (exp (t ij.2+s)) β|)
      (timeMeasure P.α) :=
    Integrable.mono_nonneg hh hm.aestronglyMeasurable (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ => sweepError_bound ν hr hp he hb _)
  refine ⟨(timeMeasure.integrable_iff P.kernel _).mp hu, ?_⟩
  have hc : capMean ν P.α P.p (P.scale ij.1) (t ij.2) =
      smooth P.α (capMass ν P.p (P.scale ij.1)) (t ij.2) :=
    capMean_eq ν P.kernel hr.power he.1 _
  rw [← timeMeasure.smooth P.kernel, hc,
    ← timeMeasure.smooth P.kernel, ← integral_const_mul, slopeError,
    ← integral_add (hi.const_mul 8) hj]
  exact integral_mono hu hh fun _ => sweepError_bound ν hr hp he hb _

end UniqueCFT.Selection.Loop
end
