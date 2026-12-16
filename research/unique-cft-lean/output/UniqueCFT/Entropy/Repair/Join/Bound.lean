module

public import UniqueCFT.Entropy.Repair.Join.Drop
import Mathlib.Tactic.Linarith

/-! The synthetic pressure density and the absolute comparison are
integrable on each angular interval. Each density is nonnegative on
the half-window for the physical signs. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Half

open Geometry Geometry.FourArc Sweep Sweep.Shoulder Set MeasureTheory Real

variable (h : Half) (f : ℝ → ℝ) {S : Finset Site → ℝ} {M N R r a β φ : ℝ}

theorem charge_integrable (hm : SiteBound S M) (N R r a β : ℝ) :
    IntegrableOn (h.charge S N R r a β) (Ioc 0 (β/2)) :=
  (integrable_const _).sub (integrable_readAt hm (joint_measurableSet _ _ _ _) _ _)

theorem charge_nonneg (hs : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (a : ℝ)
    (hb : 0 < β) (hp : β < π) (hφ : φ ∈ Ioc 0 (β/2)) :
    0 ≤ h.charge S N R r a β φ := by
  have hw := isolated_nonneg hs he (mul_pos hn (h.positive hR hr).1) hb hp
    (show φ ∈ Icc 0 β from ⟨hφ.1.le,hφ.2.trans (half_le_self hb.le)⟩)
  have ht := fromLeft_nonneg hs.submod hs.site (N*|h.signed R r|) β
    (N*h.other R r) β (rise (N*|h.signed R r|) φ)
  rw [isolated] at hw
  rw [fromLeft] at ht
  exact sub_nonneg.mpr ((sub_nonneg.mp ht).trans (sub_nonneg.mp hw))

theorem error_integrable (hm : SiteBound S M) (N R r a β : ℝ) :
    IntegrableOn (h.error f S N R r a β) (Ioc 0 (β/2)) := by
  have hh : MeasurableSet (FourArc.region (N*R) (N*r) a) :=
    ((measurable_const (a := (N*R,N*r))).prodMk measurable_id') (FourArc.measurable_region a)
  have hx : MeasurableSet ((h.link f).compared N R r a β) := by
    rw [Link.compared,ite_eq_left (show (h.link f).enlarge = true from rfl)]
    exact (measurable_side hh _ _ _ _ _).union (joint_measurableSet _ _ _ _)
  exact ((integrable_readAt hm hx _ _).sub
    (integrable_readAt hm (joint_measurableSet _ _ _ _) _ _)).abs

theorem charge_payment (S : Finset Site → ℝ) (N : ℝ)
    (hR : 0 < R) (hr : 0 < r) (a β : ℝ) :
    β * ((R+r) * (N^2*|h.signed R r| * ∫ φ in Ioc (3*β/8) (β/2),
      h.charge S N R r a β φ)) =
      referenceCost S N |h.signed R r| (h.other R r) β := by
  rw [referenceCost,h.total hR hr]
  rfl

theorem error_payment (S : Finset Site → ℝ) (N R r a β : ℝ) :
    a * ((R+r) * (N^2*|h.signed R r| * ∫ φ in Ioc 0 (β/2), h.error f S N R r a β φ)) =
      (h.link f).cost S N R r a β := by
  rw [Link.cost,mismatch,link_total,link_signed,link_other]
  rfl

end UniqueCFT.Entropy.Repair.Join.Half
end
