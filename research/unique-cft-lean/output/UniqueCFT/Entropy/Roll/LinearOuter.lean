module

public import UniqueCFT.Entropy.Roll.LinearScale
public import UniqueCFT.Entropy.Inner.Polygon.Exhaust
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity

/-! A moving disk may face an unbounded additional observation.
Exhaust only this extra observation. The selected entrance region,
its Jacobian and the path of the root stay fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real Metric Filter MeasureTheory
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner Inner.Polygon
open scoped Topology

variable {R κ h s η M : ℝ} {A W : Set ℂ} {S : Finset Site → ℝ}

def crop (W : Set ℂ) (δ : ℝ) := W ∩ ball 0 δ⁻¹

theorem crop_window (hw : MeasurableSet W) (δ : ℝ) : Window (crop W δ) :=
  ⟨hw.inter measurableSet_ball,isBounded_ball.subset inter_subset_right⟩

theorem crop_exhaust (hs : Submodular S) (hm : SiteBound S M) (ha : MeasurableSet A)
    (hw : MeasurableSet W) (z : ℂ) :
    Tendsto (fun δ => rootCost S (A ∪ crop W δ) z)
      (𝓝[>] (0:ℝ)) (𝓝 (rootCost S (A ∪ W) z)) := by
  refine rootCost_tendsto hm z (fun δ => ha.union (crop_window hw δ).measurable)
    (.of_forall fun a => lower_exhaust hs hm (fun _ _ _ hi =>
      hi.elim Or.inl (fun h => .inr h.1)) ?_)
  intro i hi
  filter_upwards [tendsto_inv_nhdsGT_zero.eventually
    (eventually_gt_atTop (dist (z + rotation a (embed i)) 0))] with δ hd
  exact hi.elim Or.inl (fun h => .inr ⟨h,mem_ball.mpr hd⟩)

def fullDensity (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (s θ : ℝ) :=
  live R κ s * (sin θ-κ) *
    (rootCost S (swept R κ s) (mark R κ s θ) -
      rootCost S (swept R κ s ∪ W) (mark R κ s θ))

def fullPrice (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (η s : ℝ) :=
  ∫ θ in sector κ η, fullDensity S R κ W s θ

namespace Run

variable (g : Run R κ h)
include g

theorem density_bound (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hη : 0 < η) (W : Set ℂ) {θ : ℝ} (hθ : θ ∈ sector κ η) :
    ‖density S R κ W s θ‖ ≤ live R κ s * (2*M) := by
  have hp := (g.pos (Ioo_subset_Icc_self ht)).le
  have hu := sub_nonneg.mpr ((lt_add_of_pos_right κ hη).trans hθ.2).le
  rw [density,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg hp hu)]
  exact mul_le_mul (mul_le_of_le_one_right hp (g.speed_le θ)) (amount_bound hs.site _ _ _ _)
    (abs_nonneg _) hp

theorem density_limit (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hη : 0 < η) (hw : MeasurableSet W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W)
    {θ : ℝ} (hθ : θ ∈ sector κ η) :
    Tendsto (fun δ => density S R κ (crop W δ) s θ) (𝓝[>] (0:ℝ))
      (𝓝 (fullDensity S R κ W s θ)) := by
  have he := crop_exhaust hs.submod hs.site (swept_open R κ s).measurableSet hw (mark R κ s θ)
  refine ((he.const_sub (rootCost S (swept R κ s) (mark R κ s θ))).const_mul
    (live R κ s * (sin θ-κ))).congr fun δ => ?_
  rw [density,g.amount_eq hs ht hη hθ (crop_window hw δ) (hd.mono_right inter_subset_left)]

theorem price_limit (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hη : 0 < η) (hw : MeasurableSet W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    Tendsto (fun δ => price S R κ (crop W δ) η s) (𝓝[>] (0:ℝ))
      (𝓝 (fullPrice S R κ W η s)) := by
  have : IsFiniteMeasure (volume.restrict (sector κ η)) :=
    isFiniteMeasure_restrict.mpr
      (measure_mono (sector_sub κ η) |>.trans_lt measure_Ioo_lt_top).ne
  refine tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (sector κ η)) (F := fun δ => density S R κ (crop W δ) s)
    (f := fullDensity S R κ W s) (fun _ => live R κ s * (2*M))
    (.of_forall fun δ => (g.density_integrable hs ht hη (crop_window hw δ)).aestronglyMeasurable)
    (.of_forall fun δ => ?_) (integrable_const _) ?_
  · filter_upwards [ae_restrict_mem (sector_measurable κ η)] with θ hθ
    exact g.density_bound hs ht hη _ hθ
  filter_upwards [ae_restrict_mem (sector_measurable κ η)] with θ hθ
  exact g.density_limit hs ht hη hw hd hθ

theorem price_nonneg (hs : StripEntropy S M) (ht : s ∈ Ioo 0 h)
    (hη : 0 < η) (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    0 ≤ price S R κ W η s := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (sector_measurable κ η)] with θ hθ
  exact mul_nonneg (mul_nonneg (g.pos (Ioo_subset_Icc_self ht)).le
    (sub_nonneg.mpr ((lt_add_of_pos_right κ hη).trans hθ.2).le))
    (g.amount_nonneg hs ht hη hθ hw hd)

end Run
end UniqueCFT.Geometry.Roll.Linear
end
