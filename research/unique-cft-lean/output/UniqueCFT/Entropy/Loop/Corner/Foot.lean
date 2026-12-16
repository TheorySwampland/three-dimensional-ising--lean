module

public import UniqueCFT.Entropy.Loop.Corner.RightAngle
public import UniqueCFT.Entropy.Loop.Corner.ProfileRate
public import UniqueCFT.Entropy.Loop.Corner.Line
import Mathlib.Tactic.Linarith

/-! The endpoint opposite the rounded shoulder is trapped between the
infinite quadrant and a straight strip of half the total depth. These
two tests have identical limiting integrals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Corner

open Set MeasureTheory Real TwoSided Inner.Polygon Filter
open scoped Topology ComplexConjugate

variable {S : Finset Site → ℝ} {M s β T K y : ℝ}

theorem foot_squeeze (h : StripEntropy S M) (hf : Inner.FlipInvariant S) (hs : 0 ≤ s)
    (hb : β ∈ Ioo 0 (π/2)) (hT : 2*s < T) (hy : y ∈ Ioo 0 (T/2)) :
    Lo S (π/2) y ≤ reading S s β T (2*T-y) ∧
      reading S s β T (2*T-y) ≤ flatRead S T y := by
  let d := Complex.mk (-abscissa s β T) (-(2*T))
  let C := front (2*T) (cap s β T)
  let A := (fun w => w+d) ⁻¹' C
  let B := (fun w => conj w + d) ⁻¹' C
  have hc : MeasurableSet C := measurable_front _ (measurable_cap _ _ _)
  have hm : MeasurableSet B := hc.preimage (Complex.continuous_conj.measurable.add measurable_const)
  have ht : 0 < T := (mul_nonneg zero_le_two hs).trans_lt hT
  have h₁ : front T 0 ⊆ B := by
    intro w hw
    have hx : 0 < w.re := by simpa using hw.2
    have hp : -w.im ∈ Ioo 0 T := hw.1
    have hr : T ≤ -(-w.im + -(2*T)) := by linarith only [hp.2]
    simp only [B,d,C,mem_preimage,front,mem_ofPred_eq,Complex.add_re,Complex.add_im,
      Complex.conj_im,Complex.conj_re,mem_Ioo,cap,min_eq_right hr]
    exact ⟨⟨by linarith only [hr,ht],by linarith only [hp.1]⟩,by linarith only [hx]⟩
  have h₂ : B ⊆ sharp (π/2) := by
    intro w hw
    rw [mem_right_angle]
    simp only [B,d,C,mem_preimage,front,mem_ofPred_eq,Complex.add_re,Complex.add_im,
      Complex.conj_im,Complex.conj_re,mem_Ioo,cap] at hw
    have hl := shoulder_below hb hs hT (lt_min hw.1.1 ht) (min_le_right _ _)
    exact ⟨by linarith only [hw.1.2],by linarith only [hl,hw.2]⟩
  have he : reading S s β T (2*T-y) = rootCost S B (Complex.mk 0 (-y)) := by
    let z := Complex.mk 0 (-y)
    have hr := rootCost_reflect (A := B) (B := A) hf 1 (fun w => by
      rw [Circle.coe_one,one_mul]; rfl) z
    have hu := inside_translate (A := A) (B := C) S d (fun _ => Iff.rfl)
      (((1:Circle) : ℂ) * conj z)
    have hz : ((1:Circle) : ℂ) * conj z + d =
        Complex.mk (-cap s β T (2*T-y)) (-(2*T-y)) := by
      apply Complex.ext
      · simp [z,d,cap,min_eq_right (by linarith only [hy.2,ht] : T ≤ 2*T-y)]
      · simp [z,d]; linarith
    rw [hz] at hu
    exact hu.trans hr
  rw [he,← Lo_vertical hf]
  exact ⟨rootCost_antitone h.submod h.site hm (measurable_sharp _) h₂ _,
    rootCost_antitone h.submod h.site (measurable_front (f := 0) T measurable_const) hm h₁ _⟩

theorem foot_limit (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hK : 0 ≤ K) (hh : Step.HalfBound S K)
    (hs : 0 ≤ s) (hb : β ∈ Ioo 0 (π/2)) :
    Tendsto (fun T => ∫ y in Ioo 0 (T/2), reading S s β T (2*T-y)) atTop
      (𝓝 (stripCeiling S / 2)) := by
  have hi := integrable_Lo h.submod h.site he hK hh ⟨pi_div_two_pos,le_rfl⟩
  have hl := intervalIntegral_tendsto_integral_Ioi 0 hi
    (show Tendsto (fun T : ℝ => T/2) atTop atTop from tendsto_id.atTop_div_const two_pos)
  have hu := flatRead_integral_limit h hf he hK hh
  rw [integral_Lo_right h hf he hK hh] at hl hu
  rw [mul_div_cancel₀ _ two_ne_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (hu.div_const 2)
  · filter_upwards [eventually_gt_atTop (2*s)] with T hT
    have ht := half_pos ((mul_nonneg zero_le_two hs).trans_lt hT)
    rw [intervalIntegral.integral_of_le ht.le,integral_Ioc_eq_integral_Ioo]
    exact setIntegral_mono_on (hi.mono_set (fun _ h => h.1))
      (integrable_reading_at h.site s β T (measurable_const.sub measurable_id') 0 (T/2))
      measurableSet_Ioo (fun _ hy => (foot_squeeze h hf hs hb hT hy).1)
  filter_upwards [eventually_gt_atTop (2*s)] with T hT
  have ht := (mul_nonneg zero_le_two hs).trans_lt hT
  have hj : IntegrableOn (flatRead S T) (Ioo 0 T) := by
    unfold flatRead
    simpa only [Pi.zero_apply,neg_zero] using
      integrable_front (f := 0) h.site T measurable_const
  rw [flatRead_integral h hf ht,mul_div_cancel_left₀ _ two_ne_zero]
  exact setIntegral_mono_on
    (integrable_reading_at h.site s β T (measurable_const.sub measurable_id') 0 (T/2))
    (hj.mono_set (Ioo_subset_Ioo_right (half_le_self ht.le))) measurableSet_Ioo
    (fun _ hy => (foot_squeeze h hf hs hb hT hy).2)

end UniqueCFT.Entropy.Sweep.Shoulder.Corner
end
