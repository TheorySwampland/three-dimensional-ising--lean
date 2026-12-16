module

public import UniqueCFT.Entropy.Loop.TorqueInfinite
public import UniqueCFT.Entropy.Loop.TorqueTail
public import UniqueCFT.Entropy.Loop.TurnGraphLift
public import UniqueCFT.Entropy.Loop.Corner.Recover
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The two shoulders realize the general strip calculation on the
actual measured curve. Its straight continuations begin before the
common pivot for every positive choice of radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real Filter MeasureTheory TwoSided Flux

variable {S : Finset Site → ℝ} {M D R r β γ : ℝ}

def negativeArm (R β r : ℝ) : Arm where
  sign := -1
  unit := Or.inr rfl
  start := R+r+1
  base := -(cos β*(R+r+1)+rise R β)/sin β
  slope := -cos β / sin β

def positiveArm (R r γ : ℝ) : Arm where
  sign := 1
  unit := Or.inl rfl
  start := R+r+1
  base := (cos γ*(R+r+1)+rise r γ)/sin γ
  slope := cos γ / sin γ

theorem negative_aligned (hR : 0 < R) (hr : 0 < r) (hβ : β ∈ Ioc 0 (1/2)) (γ : ℝ) :
    (negativeArm R β r).Aligned (curve R β r γ) := by
  refine ⟨by change 0 < R+r+1; positivity,curve_measurable _ _ _ _,curve_bounded _ _ _ _,?_⟩
  intro x hx
  simp only [negativeArm,neg_one_mul] at hx ⊢
  rw [curve,ite_eq_left (by linarith : x < 0)]
  have hh := Fillet.abscissa_tail R hβ
    (show rise R β < -x by linarith only [quarter_rise hR hβ,hR,hr,hx])
  have hh' := Fillet.axis_angle_sin hβ
  field_simp
  linarith only [hh]

theorem positive_aligned (hR : 0 < R) (hr : 0 < r) (β : ℝ) (hγ : γ ∈ Ioc 0 (1/2)) :
    (positiveArm R r γ).Aligned (curve R β r γ) := by
  refine ⟨by change 0 < R+r+1; positivity,curve_measurable _ _ _ _,curve_bounded _ _ _ _,?_⟩
  intro x hx
  simp only [positiveArm,one_mul] at hx ⊢
  rw [curve,ite_eq_right (by linarith : ¬ x < 0)]
  have hh := Fillet.abscissa_tail r hγ
    (show rise r γ < x by linarith only [quarter_rise hr hγ,hR,hr,hx])
  have hh' := Fillet.axis_angle_sin hγ
  field_simp
  linarith only [hh]

theorem curve_domain (R β r γ : ℝ) :
    chart (curve R β r γ) = joint R β r γ ∧
    flat ∩ chart (curve R β r γ) = left R β ∧
    flat ∪ chart (curve R β r γ) = right r γ := by
  have he (z : ℂ) : z ∈ chart (curve R β r γ) ↔
      z ∈ joint R β r γ := by
    rcases lt_or_ge z.im 0 with hz | hz
    · simp [chart,curve,joint,left,added,hz,hz.not_ge]
    simp [chart,curve,joint,left,added,hz,hz.not_gt]
  refine ⟨Set.ext he,?_,?_⟩
  · ext z
    rcases lt_or_ge z.im 0 with hz | hz
    · simp [flat,chart,curve,left,hz]
    simp [flat,left,hz.not_gt]
  ext z
  rcases lt_or_ge z.im 0 with hz | hz
  · simp [flat,right,hz]
  simp [flat,right,chart,added,curve,hz,hz.not_gt]

theorem negative_read (S : Finset Site → ℝ) (R β r γ : ℝ) :
    (negativeArm R β r).full S (curve R β r γ) (Iio 0) ∅ univ ∅ =ᵐ[volume.restrict (Ioi 0)]
      innerLeft S R β r γ := by
  obtain ⟨hj,hl,_⟩ := curve_domain R β r γ
  rw [hj] at hl
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : 0 < y := hy
  have he : Complex.mk (curve R β r γ (-y)) (-y) = -point R β y := by
    apply Complex.ext <;> simp [point,curve,h]
  simp only [Arm.full,source,horizontal_low,horizontal_all,hl,hj,negativeArm,
    neg_one_mul,he,innerLeft]

theorem positive_read (S : Finset Site → ℝ) (R β r γ : ℝ) :
    (positiveArm R r γ).full S (curve R β r γ) univ ∅ (Ici 0) (Iio 0)
      =ᵐ[volume.restrict (Ioi 0)] innerRight S R β r γ := by
  obtain ⟨hj,_,hr⟩ := curve_domain R β r γ
  rw [hj] at hr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
  have h : 0 < y := hy
  have he : Complex.mk (curve R β r γ y) y = point r γ y := by
    apply Complex.ext <;> simp [point,curve,h.not_gt]
  simp only [Arm.full,source,horizontal_high,horizontal_all,hr,hj,positiveArm,
    one_mul,he,innerRight]

theorem inner_balance (h : StripEntropy S M) (he : ExteriorDecay S)
    (hh : Step.HalfBound S D) (hk : 0 ≤ D) (hp : AllPanels S) :
    InnerBalance S := by
  intro R r hR hr β hβ γ hγ
  obtain ⟨hi,hj,hs⟩ := complete_balance h.submod h.translate h.nonneg h.site h.empty he hh hk hp
    (negative_aligned hR hr hβ γ) (positive_aligned hR hr β hγ) rfl rfl rfl
    (curve_regular hR hr hβ hγ)
    (fun q => curve_regular_lifted hR hr hβ hγ (R+r+1) q (by linarith))
  have hl := negative_read S R β r γ
  have hr' := positive_read S R β r γ
  exact ⟨hi.congr hl,hj.congr hr',(integral_congr_ae hl).symm.trans
    (hs.trans (integral_congr_ae hr'))⟩

end UniqueCFT.Entropy.Sweep.Shoulder
end
