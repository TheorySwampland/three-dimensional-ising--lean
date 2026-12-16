module

public import UniqueCFT.Selection.PotentialExtension
public import UniqueCFT.Entropy.Loop.ForceWork
import Mathlib.Tactic.Linarith

/-! Angular extension of an actual shoulder with the opposite angle
held fixed. The two pressure differences on the common arc reduce
to the difference of the two isolated deficits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real

variable {S : Finset Site → ℝ} {M s u β γ η : ℝ}

def read (S : Finset Site → ℝ) (s u β γ : ℝ) : WingRead where
  ray := (∫ y in Ioi (rise s β), fromLeft S s β u γ y) / sin β
  isolated φ := TwoSided.pressure S (left s β) (-point s β (rise s φ))
  actual φ := TwoSided.pressure S (joint s β u γ) (-point s β (rise s φ))

theorem read_sine (h : StripEntropy S M) (s u β γ : ℝ) :
    IntervalIntegrable (fun φ => sin φ * (read S s u β γ).gap φ) volume 0 β := by
  have hi : IntervalIntegrable (fun φ => fromLeft S s β u γ (rise s φ)) volume 0 β := by
    have hr : Continuous (rise s) := by unfold rise; fun_prop
    have hu := measurable_fromLeft S (measurable_const (a := s)) (measurable_const (a := β))
      (measurable_const (a := u)) (measurable_const (a := γ)) hr.measurable
    apply (intervalIntegrable_const (c := M+M)).mono_fun' hu.aestronglyMeasurable
    filter_upwards with φ
    rw [Real.norm_eq_abs,fromLeft]
    exact (abs_sub _ _).trans (add_le_add (TwoSided.pressure_bound h.site _ _)
      (TwoSided.pressure_bound h.site _ _))
  exact hi.continuousOn_mul continuous_sin.continuousOn

theorem read_force (h : StripEntropy S M) (g : Balance S η)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hg : γ ∈ Ioc 0 η) :
    (read S s u β γ).force 1 s β = mixed S s β u γ := by
  have hi := g.integrable_left h.submod h.site hs hu hb hg
  have hj := hi.mono_set (Ioi_subset_Ioi (rise_nonneg hs.le β))
  have he := intervalIntegral.integral_interval_add_Ioi hi hj
  rw [integral_rise hs.le hb.1.le (hb.2.trans g.angle.le)] at he
  have hp := sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans_lt g.angle)
  rw [WingRead.force, one_mul, one_pow, one_mul]
  change sin β * ((∫ y in Ioi (rise s β), fromLeft S s β u γ y) / sin β) +
    s * (∫ φ in (0 : ℝ)..β, sin φ * fromLeft S s β u γ (rise s φ)) = _
  rw [mul_div_cancel₀ _ hp.ne', add_comm]
  exact he

theorem half_mem (hb : β ∈ Ioc 0 η) : β / 2 ∈ Ioc 0 η :=
  ⟨half_pos hb.1,(half_lt_self hb.1).le.trans hb.2⟩

theorem read_shrinks (h : StripEntropy S M) (hs : 0 < s) (u γ : ℝ)
    (hb : 0 < β) (hp : β < π) {φ : ℝ} (hφ : φ ∈ Ioo 0 (β / 4)) :
    (read S s u (β/2) γ).actual φ ≤ (read S s u β γ).actual φ := by
  have h₁ : φ ∈ Icc 0 (β/2) := ⟨hφ.1.le,by linarith only [hφ.2,hb]⟩
  have h₂ : φ ∈ Icc 0 β := ⟨hφ.1.le,by linarith only [hφ.2,hb]⟩
  simp only [read, point_rise hs.le ((half_lt_self hb).trans hp) h₁,point_rise hs.le hp h₂]
  exact TwoSided.pressure_antitone h.submod h.site (joint_measurableSet _ _ _ _)
    (joint_measurableSet _ _ _ _) (union_subset_union
      (left_antitone s (half_pos hb) (half_lt_self hb).le hp) Subset.rfl) _

theorem read_ray_le (h : StripEntropy S M) (g : Balance S η)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hg : γ ∈ Ioc 0 η) (hle : γ ≤ β) :
    (read S s u β γ).ray ≤ ray S s u β := by
  have ht := Ioi_subset_Ioi (rise_nonneg hs.le β)
  exact div_le_div_of_nonneg_right (integral_mono
    ((g.integrable_left h.submod h.site hs hu hb hg).mono_set ht)
    ((g.integrable_left h.submod h.site hs hu hb hb).mono_set ht)
    (fromLeft_mono h.submod h.site s β hu hg.1 hle (hb.2.trans_lt g.angle)))
    (sin_pos_of_pos_of_lt_pi hb.1 (hb.2.trans_lt g.angle)).le

end UniqueCFT.Selection.WingMotion
end
