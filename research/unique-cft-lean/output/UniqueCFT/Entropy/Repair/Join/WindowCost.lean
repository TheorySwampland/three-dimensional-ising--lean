module

public import UniqueCFT.Entropy.Repair.Mismatch
public import UniqueCFT.Entropy.Repair.Isolated
public import UniqueCFT.Entropy.Repair.Payment
import Mathlib.Tactic.Linarith

/-! The reference on the final quarter of a half-angle.
It is the sum of an isolated disk discrepancy and a nonnegative
payment for adding the opposite shoulder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join

open Geometry Sweep Sweep.Shoulder MeasureTheory Real Set

variable {S : Finset Site → ℝ} {M N s u r β φ : ℝ}

def referenceCost (S : Finset Site → ℝ) (N s u β : ℝ) :=
  β * ((s+u) * (N^2*s * ∫ φ in Ioc (3*β/8) (β/2),
    (rootMean S (N*s) - readAt S (joint (N*s) β (N*u) β) (N*s) β φ)))

theorem referenceCost_nonneg (h : StripEntropy S M) (he : ExteriorDecay S)
    (hn : 0 < N) (hs : 0 < s) (hu : 0 < u) (hb : 0 < β) (hp : β < π) :
    0 ≤ referenceCost S N s u β := by
  apply mul_nonneg hb.le
  apply mul_nonneg (add_pos hs hu).le
  apply mul_nonneg (mul_pos (sq_pos_of_pos hn) hs).le
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hw := isolated_nonneg h he (mul_pos hn hs) hb hp
    (show x ∈ Icc 0 β from ⟨by linarith only [hb,hx.1],by linarith only [hb,hx.2]⟩)
  have ht := fromLeft_nonneg h.submod h.site (N*s) β (N*u) β (rise (N*s) x)
  rw [isolated] at hw
  rw [fromLeft] at ht
  rw [Pi.zero_apply,readAt]
  exact sub_nonneg.mpr ((sub_nonneg.mp ht).trans (sub_nonneg.mp hw))

theorem referenceCost_split (h : StripEntropy S M) (N s u β : ℝ) :
    referenceCost S N s u β =
      β * ((s+u) * (N^2*s * ∫ φ in Ioc (3*β/8) (β/2), isolated S (N*s) β φ)) +
      β * ((s+u) * (N^2*s * ∫ φ in Ioc (3*β/8) (β/2),
        fromLeft S (N*s) β (N*u) β (rise (N*s) φ))) := by
  rw [referenceCost,← mul_add,← mul_add,← mul_add,
    ← integral_add (integrable_isolated h.site _ _ _ _).1 (integrable_gap h.site _ _ _ _ _).1]
  simp only [readAt,isolated,fromLeft,sub_add_sub_cancel]

end UniqueCFT.Entropy.Repair.Join
end
