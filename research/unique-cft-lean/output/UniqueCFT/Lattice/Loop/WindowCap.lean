module

public import UniqueCFT.Entropy.Repair.Join.WindowWeight
public import UniqueCFT.Lattice.Loop.WingLimit

/-! On the reference band a fixed fraction of the disk density is
retained by the cap weight. Thus the full disk term on this band tends
to zero for both physical radius labels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Inner
open Entropy.Repair.Join FiniteArm

variable (ν : CriticalState) {p C η ε β : ℝ} {P : AngularProfile}

private theorem weight_lower (hp : p ≤ 1) (he : 0 < ε)
    (hb : β ∈ Icc (ε/4) (ε/3)) {θ : ℝ} (hx : θ ∈ Ioc (3*β/8) (β/2)) :
    (1:ℝ)/16 ≤ capWeight p ε θ := by
  have hθ : 0 < θ := by linarith only [he,hb.1,hx.1]
  have hu : θ ≤ ε := by linarith only [he,hb.2,hx.2]
  refine le_min ?_ ((by norm_num : (1:ℝ)/16 ≤ 1).trans ((one_le_div hθ).mpr hu))
  have hr : θ/ε ≤ (θ/ε)^p := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge (div_pos hθ he)
      ((div_le_one he).mpr hu) hp
  exact le_trans ((le_div_iff₀ he).mpr (by linarith only [he,hb.1,hx.1])) hr

theorem referenceSlice_bound (hr : Reserve p C η) (hp : p ≤ 1)
    (he : ε ∈ Ioc 0 η) (hb : β ∈ Icc (ε/4) (ε/3)) (t : ℝ) :
    |referenceSlice (planeEntropy ν) (exp t) β| ≤ 8 * capMass ν p ε t := by
  have hs : Ioc (3*β/8) (β/2) ⊆ Ioo 0 (π/2) := by
    intro θ hx
    exact ⟨by linarith only [he.1,hb.1,hx.1],
      by linarith only [he.2,hr.small,hb.2,hx.2,pi_gt_three]⟩
  have hi := capMass_integrable ν hr.power he.1 t
  have hk : (∫ θ in Ioc (3*β/8) (β/2),
      capWeight p ε θ * fullProfile (planeEntropy ν) (exp t) θ) ≤ capMass ν p ε t := by
    apply setIntegral_mono_set hi _ hs.eventuallySubset
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    exact mul_nonneg (capWeight.nonneg p he.1 hθ.1) (fullProfile_nonneg ν (exp_pos _) hθ)
  apply le_trans _ (mul_le_mul_of_nonneg_left hk (by norm_num : (0:ℝ) ≤ 8))
  rw [referenceSlice,←Real.norm_eq_abs,←integral_const_mul]
  apply norm_integral_le_of_norm_le ((hi.mono_set hs).const_mul 8)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hf := fullProfile_nonneg ν (exp_pos t) (hs hθ)
  have hw := mul_le_mul_of_nonneg_right (weight_lower hp he.1 hb hθ) hf
  unfold fullProfile at hf hw ⊢
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith only [hf] :
    0 ≤ fullCharge (planeEntropy ν) (exp t) θ)]
  linarith only [hw]

theorem referenceSlice_band (hr : Reserve P.p C P.η) (hp : P.p ≤ 1)
    (t : ℕ → ℝ) (ij : ℕ × ℕ) (hb : β ∈ Icc (P.scale ij.1/4) (P.scale ij.1/3)) :
    Weighted P.α (fun s => |referenceSlice (planeEntropy ν) (exp s) β|) (t ij.2) ∧
    smooth P.α (fun s => |referenceSlice (planeEntropy ν) (exp s) β|) (t ij.2) ≤
      8 * capMean ν P.α P.p (P.scale ij.1) (t ij.2) := by
  have he := P.admissible ij.1
  have hi := (timeMeasure.integrable_iff P.kernel _).mpr
    (capMass_weighted ν P.kernel hr.power he.1 (t ij.2))
  have hm : Measurable (fun s => |referenceSlice (planeEntropy ν) (exp (t ij.2+s)) β|) :=
    continuous_abs.measurable.comp (measurable_referenceSlice (planeStripEntropy ν)
      (measurable_exp.comp (measurable_const.add measurable_id')) measurable_const)
  have hu : Integrable (fun s => |referenceSlice (planeEntropy ν) (exp (t ij.2+s)) β|)
      (timeMeasure P.α) :=
    Integrable.mono_nonneg (hi.const_mul 8) hm.aestronglyMeasurable
      (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall fun _ => referenceSlice_bound ν hr hp he hb _)
  refine ⟨(timeMeasure.integrable_iff P.kernel _).mp hu, ?_⟩
  rw [←timeMeasure.smooth P.kernel,capMean_eq ν P.kernel hr.power he.1,
    ←timeMeasure.smooth P.kernel,←integral_const_mul]
  exact integral_mono hu (hi.const_mul 8) fun _ => referenceSlice_bound ν hr hp he hb _

theorem RetainedLimit.referenceSlice {Ω : Type*} [MeasurableSpace Ω] {t : ℕ → ℝ}
    {ν : CriticalState} (h : RetainedLimit ν P C t) (Q : AngularProbe P Ω) :
    Q.RadiusLimit t (Entropy.Repair.Join.referenceSlice (planeEntropy ν)) := by
  have ht := h.cap.const_mul 8
  rw [mul_zero] at ht
  exact AngularProbe.RadiusLimit.of_band
    (measurable_referenceSlice (planeStripEntropy ν) measurable_fst measurable_snd)
    ht (Eventually.of_forall fun ij _ hb => referenceSlice_band ν h.reserve
      (by linarith only [h.exponent]) t ij hb)

end UniqueCFT.Selection.Loop
end
