module

public import UniqueCFT.Entropy.Roll.LinearSlice
public import UniqueCFT.Entropy.Roll.Physical
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Truncated angular samples in physical length coordinates. The
angle may be reflected before the angular pressure is read. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep ArcLoop

variable {R r κ h s N M a L B ψ : ℝ} {S : Finset Site → ℝ} {f : ℝ → ℝ}

theorem sample_measurable (hs : StripEntropy S M) (hf : Measurable f) (N R r ψ : ℝ) :
    Measurable (capSample S N R r f ψ) := by
  have he := capSample_measurable (Ω := ℝ) hs (measurable_const (a := N))
    (measurable_const (a := R)) (measurable_const (a := r)) hf
  exact he.comp (measurable_const (a := ((0:ℝ),ψ)) |>.prodMk measurable_id)

theorem translated_integrable (hs : StripEntropy S M) (hf : Measurable f)
    (N R r ψ a L B c : ℝ) :
    IntegrableOn (fun θ => c*capSample S N R r f ψ (θ-a)) (Ioc (a+L) (a+B)) := by
  have hm := (sample_measurable hs hf N R r ψ).comp (measurable_id'.sub_const a)
  apply Integrable.of_bound (hm.const_mul c).aestronglyMeasurable (|c| *(|N^2*r| *(M+M)))
  filter_upwards with θ
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (capSample_bound hs.site _ _ _ _ _ _) (abs_nonneg _)

theorem translated_integral (hL : L ≤ B) (N R r ψ a c : ℝ) (f : ℝ → ℝ) :
    (∫ θ in Ioc (a+L) (a+B), c*capSample S N R r f ψ (θ-a)) =
      c*(∫ φ in Ioc L B, capSample S N R r f ψ φ) := by
  rw [← intervalIntegral.integral_of_le (add_le_add_right hL a),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_comp_sub_right,
    add_sub_cancel_left,add_sub_cancel_left,intervalIntegral.integral_of_le hL]

namespace Run

variable (g : Run r κ h)
include g

theorem scaled_gap (hn : 0 < N) (hg : r ≤ 2*R) (ht : s ∈ Icc 0 h) :
    Gap (N*R+N*r) (N*live r κ s) := by
  have hx : live r κ s ≤ 2*(R+κ*s) := by
    linarith only [g.radius_le ht,hg,mul_nonneg g.slope.1.le ht.1]
  have hh := Gap.scaled hn (g.pos ht) hx
  rwa [show N*(R+κ*s)+N*live r κ s = N*R+N*r by unfold live; ring] at hh

theorem sample_integrable (hs : StripEntropy S M) (hf : Measurable f)
    (N R ψ L B : ℝ) :
    IntervalIntegrable (fun s =>
      ∫ φ in Ioc L B, capSample S N (R+κ*s) (live r κ s) f ψ φ) volume 0 h := by
  have ha : Measurable (fun s : ℝ => R+κ*s) := measurable_const.add (measurable_const.mul measurable_id)
  have hb : Measurable (live r κ) := measurable_const.sub (measurable_const.mul measurable_id)
  have he := capSample_measurable hs (measurable_const (a := N)) ha hb hf
  have hm : Measurable (fun p : ℝ × ℝ =>
      capSample S N (R+κ*p.1) (live r κ p.1) f ψ p.2) :=
    he.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le g.duration]
  apply Integrable.of_bound hm.stronglyMeasurable.integral_prod_right.aestronglyMeasurable
    (N^2*r*(M+M)*volume.real (Ioc L B))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s ht
  refine norm_setIntegral_le_of_norm_le_const measure_Ioc_lt_top fun φ _ => ?_
  rw [Real.norm_eq_abs]
  have hp := Ioc_subset_Icc_self ht
  have hn := (abs_nonneg _).trans (hs.site 0 ∅)
  refine (capSample_bound hs.site _ _ _ _ _ _).trans ?_
  rw [abs_of_nonneg (mul_nonneg (sq_nonneg N) (g.pos hp).le)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (g.radius_le hp)
    (sq_nonneg N)) (add_nonneg hn hn)

end Run
end UniqueCFT.Geometry.Roll.Linear
end
