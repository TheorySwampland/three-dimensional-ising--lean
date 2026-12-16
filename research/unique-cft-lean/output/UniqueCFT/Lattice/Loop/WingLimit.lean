module

public import UniqueCFT.Lattice.Loop.CapLimit
public import UniqueCFT.Lattice.Loop.SweepError
public import UniqueCFT.Lattice.Loop.ForceSoloBand

/-! Both one-radius endpoint errors follow from the same retained
slope limit. The finite-arm and sector bounds are independent of the
chosen quiet sequence and of the physical angular law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.Loop

open MeasureTheory Set Real Filter QFTModel.Ising3D Entropy.Sweep Entropy.Sweep.Shoulder FiniteArm
open scoped Topology

variable {ν : CriticalState} {P : AngularProfile} {c D K A C δ L : ℝ} {t : ℕ → ℝ}
    {Ω : Type*} [MeasurableSpace Ω] (Q : AngularProbe P Ω)

theorem RetainedLimit.sweep (h : RetainedLimit ν P C t) :
    Q.RadiusLimit t (sweepError (planeEntropy ν)) := by
  have ht := (h.cap.const_mul 8).add h.error
  rw [mul_zero,add_zero] at ht
  exact AngularProbe.RadiusLimit.of_band
    (measurable_sweepError (planeStripEntropy ν) measurable_fst measurable_snd)
    ht (Eventually.of_forall fun ij _ hb => sweepError_band ν h.reserve
      (by linarith only [h.exponent]) t ij hb)

theorem RetainedLimit.solo (h : RetainedLimit ν P C t)
    (hf : FarArmBound ν P.α P.η c D K A) (hc : 0 < c) (hc' : c ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hu : ∃ B : ℝ, ∀ᶠ ij in iteratedTail, armReading ν P.α 1 (t ij.2) ≤ B) :
    Q.RadiusLimit t (soloError (planeEntropy ν)) := by
  obtain ⟨B,hB⟩ := hu
  have hs : Tendsto (fun ij => (P.scale ij.1)^(1/32:ℝ)) iteratedTail (𝓝 0) := by
    have hp : (0:ℝ) < 1/32 := by norm_num
    have hl := (P.small.mono_right nhdsWithin_le_nhds).rpow_const (p := 1/32) (Or.inr hp.le)
    rw [zero_rpow hp.ne'] at hl
    exact hl.comp (tendsto_fst.mono_left curry_le_prod)
  have ht := ((hs.const_mul (64*A)).mul_const (1+B)).add
    ((h.cap.const_mul (2/c^2+1)).const_mul (K+1))
  simp only [mul_zero,zero_mul,add_zero] at ht
  apply AngularProbe.RadiusLimit.of_band (E := soloError (planeEntropy ν)) (Q := Q) (t := t)
    (measurable_soloError (planeStripEntropy ν) measurable_fst measurable_snd) ht
  filter_upwards [hB] with ij hj
  intro β hb
  have he := P.admissible ij.1
  have hb' : β ∈ Ioo 0 π :=
    ⟨by linarith only [hb.1,he.1], by linarith only [hb.2,he.2,h.reserve.small,pi_gt_three]⟩
  have hn (s : ℝ) := soloError_nonneg (planeStripEntropy ν) (planeEntropy_horizontalFlip ν)
    (planeExteriorDecay ν) (exp_pos s) hb'.1 hb'.2
  obtain ⟨hi,hx⟩ := hf.solo_band P.kernel h.reserve.small.le h.reserve.power h.exponent
    hc hc' hD hK hA he hb (t ij.2)
  simp only [abs_of_nonneg (hn _)]
  exact ⟨hi,hx.trans (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add_right hj 1) (mul_nonneg (by positivity) (rpow_nonneg he.1.le _))) _)⟩

theorem RetainedLimit.wing (h : RetainedLimit ν P C t)
    (hf : FarArmBound ν P.α P.η c D K A) (hc : 0 < c) (hc' : c ≤ 1)
    (hD : 0 ≤ D) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (hl : PolygonLoss ν P.α P.p C P.η δ L) (hd : 0 < δ) (hL : 0 ≤ L) :
    Q.WingLimit (planeEntropy ν) t :=
  ⟨h.solo Q hf hc hc' hD hK hA (h.arm_bounded hl hd hL),h.sweep Q⟩

end UniqueCFT.Selection.Loop
end
