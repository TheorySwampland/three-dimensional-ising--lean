module

public import UniqueCFT.Entropy.Loop.ForceReflection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The single-shoulder deformation weight is symmetric about the
bisector. Folding the circular integral preserves the coefficient
of the straight-arm comparison at small openings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real MeasureTheory

def filletWeight (β θ : ℝ) := cos θ - 1 + tan (β / 2) * sin θ

def deficit (S : Finset Site → ℝ) (r β : ℝ) :=
  2 * r^2 * ∫ θ in Ioc 0 β, filletWeight β θ * isolated S r β θ

variable {S : Finset Site → ℝ} {M β θ r : ℝ}

theorem filletWeight_eq (hb : β ∈ Ioo 0 π) (θ : ℝ) :
    filletWeight β θ = cos (β/2 - θ) / cos (β/2) - 1 := by
  have hc := cos_pos_of_mem_Ioo (show β/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb.1,pi_pos],by linarith only [hb.2]⟩)
  rw [filletWeight, tan_eq_sin_div_cos, cos_sub]
  field_simp
  ring

theorem filletWeight_reflect (hb : β ∈ Ioo 0 π) (θ : ℝ) :
    filletWeight β (β-θ) = filletWeight β θ := by
  rw [filletWeight_eq hb,filletWeight_eq hb,show β/2 - (β-θ) = -(β/2 - θ) by ring,cos_neg]

theorem filletWeight_le (β θ : ℝ) :
    filletWeight β θ ≤ tan (β/2) * sin θ :=
  add_le_of_nonpos_left (sub_nonpos.mpr (cos_le_one _))

theorem filletWeight_nonneg (hb : β ∈ Ioo 0 π) (ht : θ ∈ Icc 0 β) :
    0 ≤ filletWeight β θ := by
  have hc := cos_pos_of_mem_Ioo (show β/2 ∈ Ioo (-(π/2)) (π/2) from
    ⟨by linarith only [hb.1,pi_pos],by linarith only [hb.2]⟩)
  rw [filletWeight_eq hb,sub_nonneg,one_le_div hc,←cos_abs (β/2-θ)]
  exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hb.1,hb.2])
    (abs_le.mpr ⟨by linarith only [ht.2],by linarith only [ht.1]⟩)

theorem fillet_integrable (hm : SiteBound S M) (r β x y : ℝ) :
    IntervalIntegrable (fun θ => filletWeight β θ * isolated S r β θ) volume x y := by
  have hc : Continuous (filletWeight β) := by unfold filletWeight; fun_prop
  exact (integrable_isolated hm _ _ _ _).continuousOn_mul hc.continuousOn

theorem deficit_fold (hm : SiteBound S M) (hf : Inner.FlipInvariant S)
    (hr : 0 < r) (hb : β ∈ Ioo 0 π) :
    deficit S r β = 4 * r^2 * ∫ θ in Ioc 0 (β/2), filletWeight β θ * isolated S r β θ := by
  let f (θ : ℝ) := filletWeight β θ * isolated S r β θ
  have hd := intervalIntegral.integral_comp_sub_left (a := 0) (b := β/2) f β
  rw [sub_zero,sub_half] at hd
  have he : (∫ θ in (0:ℝ)..(β/2), f (β-θ)) = ∫ θ in (0:ℝ)..(β/2), f θ := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le (half_pos hb.1).le]
    intro θ hθ
    exact congrArg₂ (· * ·) (filletWeight_reflect hb θ)
      (isolated_reflect hf hr hb ⟨hθ.1,hθ.2.trans (half_le_self hb.1.le)⟩)
  rw [he] at hd
  unfold f at hd
  rw [deficit,←intervalIntegral.integral_of_le hb.1.le,
    ←intervalIntegral.integral_of_le (half_pos hb.1).le,
    ←intervalIntegral.integral_add_adjacent_intervals (fillet_integrable hm r β 0 (β/2))
      (fillet_integrable hm r β (β/2) β),←hd]
  ring

theorem deficit_upper (h : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hr : 0 < r) (hb : β ∈ Ioo 0 π) :
    deficit S r β ≤ 4 * tan (β/2) *
      ∫ θ in Ioc 0 (β/2), sin θ * (r^2 * isolated S r β θ) := by
  have hi := ((integrable_isolated h.site r β 0 (β/2)).const_mul (r^2)).continuousOn_mul
    continuous_sin.continuousOn
  rw [deficit_fold h.site hf hr hb, ←integral_const_mul,←integral_const_mul]
  apply integral_mono_ae
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hb.1).le).mp
      (fillet_integrable h.site r β _ _)).const_mul _)
    (((intervalIntegrable_iff_integrableOn_Ioc_of_le (half_pos hb.1).le).mp hi).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  have hn := isolated_nonneg h he hr hb.1 hb.2 ⟨hθ.1.le,hθ.2.trans (half_le_self hb.1.le)⟩
  have hu := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (filletWeight_le β θ) hn) (sq_nonneg r)
  linarith only [hu]

end UniqueCFT.Entropy.Sweep.Shoulder
end
