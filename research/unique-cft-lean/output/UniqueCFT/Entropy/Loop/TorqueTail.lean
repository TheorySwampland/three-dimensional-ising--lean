module

public import UniqueCFT.Entropy.Loop.TorqueDecay
public import UniqueCFT.Entropy.Loop.Fillet.TangentRay
public import UniqueCFT.Entropy.Strip.Rate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Above half the radius both conditions around the probe contain
the same straight patch of radius half its height. The resulting
horizontal force tail is uniform in the opposite radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Filter MeasureTheory TwoSided

variable {S : Finset Site → ℝ} {K M s β Y y : ℝ}

theorem quarter_rise (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    rise s β ≤ s/4 := by
  have h₁ := sin_le (x := β) hb.1.le
  have h₂ := Fillet.axis_angle_sin hb
  have h₃ := Fillet.axis_angle_cos hb
  have he : 1-cos β ≤ 1/4 := by
    nlinarith only [h₁,h₂,h₃,hb.2,cos_le_one β,sin_sq_add_cos_sq β]
  rw [rise]
  linarith only [mul_le_mul_of_nonneg_left he hs.le]

theorem straight_face (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : s/2 < y)
    {A : Set ℂ} (h : ∀ z : ℂ, z.im < 0 → (z ∈ A ↔ -abscissa s β (-z.im) < z.re)) :
    Flux.Straight A (-point s β y) (cos β / sin β) (y/2) := by
  intro w hw
  have ht := (Complex.abs_im_le_norm _).trans_lt hw
  have h₁ := (abs_lt.mp ht).2
  simp only [point,Complex.sub_im,Complex.neg_im,Complex.ofReal_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.ofReal_re,mul_one,mul_zero,add_zero,
    zero_add] at h₁
  have hw' : w.im < 0 := by linarith
  have hr := quarter_rise hs hb
  have h₂ := Fillet.abscissa_tail s hb (show rise s β < y by linarith)
  have h₃ := Fillet.abscissa_tail s hb (show rise s β < -w.im by linarith)
  have hp := Fillet.axis_angle_sin hb
  rw [h w hw']
  simp only [point,Complex.neg_im,Complex.neg_re,Complex.ofReal_im,Complex.mul_im,
    Complex.I_re,Complex.I_im,Complex.add_im,Complex.ofReal_re,mul_one,mul_zero,add_zero,
    zero_add,Complex.add_re,Complex.mul_re,sub_zero]
  rw [div_mul_eq_mul_div,div_lt_iff₀ hp,←mul_lt_mul_iff_right₀ hp]
  constructor <;> intro he <;> linarith only [h₂,h₃,he]

theorem force_tail_bound (h : StripEntropy S M) (he : ExteriorDecay S) (hh : Step.HalfBound S K)
    (hs : 0 < s) (u : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) (hy : s/2 < y) :
    |fromLeft S s β u β y| ≤ Step.rate K (y/2) + Step.rate K (y/2) := by
  have hl := straight_face (A := left s β) hs hb hy
    (fun _ hx => ⟨fun h' => h'.2,fun h' => ⟨hx,h'⟩⟩)
  have hr := straight_face (A := joint s β u β) hs hb hy (by
    intro z hz
    exact ⟨fun h' => (h'.resolve_right fun ha => hz.not_ge ha.1).2,
      fun h' => Or.inl ⟨hz,h'⟩⟩)
  have hp : 0 < y/2 := by linarith
  exact (_root_.abs_sub _ _).trans
    (add_le_add (hl.pressure_bound h.submod h.site he hh (left_measurableSet _ _) hp)
      (hr.pressure_bound h.submod h.site he hh (joint_measurableSet _ _ _ _) hp))

theorem force_tail (h : StripEntropy S M) (he : ExteriorDecay S)
    (hh : Step.HalfBound S K) (hk : 0 ≤ K) (hs : 0 < s) (u : ℝ)
    (hb : β ∈ Icc (1/8:ℝ) (1/4)) (hy : s/2 ≤ Y) :
    (∫ y in Ioi Y, fromLeft S s β u β y) ≤ 32*K*(1+Real.log (2+Y))/(1+Y) := by
  have hb' : β ∈ Ioc 0 (1/2:ℝ) := ⟨by linarith only [hb.1],by linarith only [hb.2]⟩
  exact (Flux.majorant_tail (g := fromLeft S s β u β)
    (measurable_fromLeft S measurable_const measurable_const measurable_const measurable_const
      measurable_id') hk ((half_pos hs).le.trans hy)
    (fun _ hy' => force_tail_bound h he hh hs u hb' (hy.trans_lt hy'))).2

end UniqueCFT.Entropy.Sweep.Shoulder
end
