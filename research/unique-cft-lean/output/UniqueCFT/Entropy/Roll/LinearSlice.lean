module

public import UniqueCFT.Entropy.Roll.LinearRoot
import Mathlib.Tactic.Linarith

/-! A pointwise-in-time test of any measurable part of the exposed
cap. The error is charged on a semicircle, independent of the cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open UniqueCFT.Entropy.Sweep.Roll.Guard

variable {R κ h s θ η y M : ℝ} {A W : Set ℂ} {T : Set ℝ} {F : ℝ → ℝ} {S : Finset Site → ℝ}

def density (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (s θ : ℝ) :=
  live R κ s * (sin θ-κ) * amount S R κ W (mark R κ s θ)

def price (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (η s : ℝ) :=
  ∫ θ in sector κ η, density S R κ W s θ

theorem sector_sub (κ η : ℝ) : sector κ η ⊆ Ioo 0 π := fun _ ht => ht.1

namespace Run

variable (g : Run R κ h)
include g

theorem speed_le (θ : ℝ) : sin θ - κ ≤ 1 :=
  (sub_le_self _ g.slope.1.le).trans (sin_le_one θ)

theorem density_integrable (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hη : 0 < η) (hw : Window W) : IntegrableOn (density S R κ W s) (sector κ η) := by
  have hp := (g.pos (Ioo_subset_Icc_self ht)).le
  have hi : Measurable (mark R κ s) := (mark_continuous R κ).measurable.comp
    (measurable_const.prodMk measurable_id)
  have hm : Measurable (density S R κ W s) :=
    (measurable_const.mul (measurable_sin.sub measurable_const)).mul
      ((measurable_amount S R g.slope.1.le hw).comp hi)
  have : IsFiniteMeasure (volume.restrict (sector κ η)) :=
    isFiniteMeasure_restrict.mpr
      (measure_mono (sector_sub κ η) |>.trans_lt measure_Ioo_lt_top).ne
  apply Integrable.of_bound hm.aestronglyMeasurable (live R κ s * (2*M))
  filter_upwards [ae_restrict_mem (sector_measurable κ η)] with θ hθ
  have hu := sub_nonneg.mpr ((lt_add_of_pos_right κ hη).trans hθ.2).le
  rw [density,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hp hu)]
  exact mul_le_mul (mul_le_of_le_one_right hp (g.speed_le θ)) (amount_bound hs.site _ _ _ _)
    (abs_nonneg _) hp

theorem slice (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hy : 4*h ≤ y*R) (hη : 0 < η) (hw : Window W)
    (hd : Disjoint (swept R κ h \ closedBall 0 R) W)
    (ha : MeasurableSet A) (hi : ∀ z ∈ A, z+(s:ℂ) ∈ swept R κ s ∪ W)
    (hm : MeasurableSet T) (hT : T ⊆ sector κ η)
    (hf : IntegrableOn F T)
    (he : ∀ θ ∈ T, F θ ≤ live R κ s * (sin θ-κ) *
      (rootMean S (live R κ s) - rootCost S A (capPoint (live R κ s) 0 θ))) :
    (∫ θ in T, F θ) ≤ price S R κ W η s + π * (live R κ s * remoteLoss S y η (live R κ s)) := by
  have hp := g.pos (Ioo_subset_Icc_self ht)
  have hq := remote_nonneg hs.submod hη hp y
  have hn := mul_nonneg hp.le hq
  have hj := g.density_integrable hs ht hη hw
  have hh : IntegrableOn (fun _ => live R κ s * remoteLoss S y η (live R κ s)) T :=
    integrableOn_const (measure_mono (hT.trans (sector_sub κ η)) |>.trans_lt measure_Ioo_lt_top).ne
  have hu := hj.mono_set hT
  have hb : (∫ θ in T, density S R κ W s θ) ≤ price S R κ W η s := by
    apply setIntegral_mono_set hj _ hT.eventuallySubset
    filter_upwards [ae_restrict_mem (sector_measurable κ η)] with θ hθ
    exact mul_nonneg (mul_nonneg hp.le
      (sub_nonneg.mpr ((lt_add_of_pos_right κ hη).trans hθ.2).le))
      (g.amount_nonneg hs ht hη hθ hw hd)
  have hc : volume.real T ≤ π := by
    have hu' : volume.real T ≤ volume.real (Ioo 0 π) := measureReal_mono (hT.trans (sector_sub κ η)) measure_Ioo_lt_top.ne
    rwa [volume_real_Ioo,sub_zero,max_eq_left pi_pos.le] at hu'
  refine (setIntegral_mono_on hf (hu.add hh) hm ?_).trans ?_
  · intro θ hθ
    have hx := (lt_add_of_pos_right κ hη).trans (hT hθ).2
    have hv := mul_nonneg hp.le (sub_nonneg.mpr hx.le)
    refine (he θ hθ).trans ((mul_le_mul_of_nonneg_left
      (g.root_bound hs ht hy hη (hT hθ) hw hd ha hi) hv).trans ?_)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hp.le (g.speed_le θ)) hq)
  · simp only [Pi.add_def]
    rw [integral_add hu hh,setIntegral_const,smul_eq_mul]
    exact add_le_add hb (mul_le_mul_of_nonneg_right hc hn)

end Run
end UniqueCFT.Geometry.Roll.Linear
end
