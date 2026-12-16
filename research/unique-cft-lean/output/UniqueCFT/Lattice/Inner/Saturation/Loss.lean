module

public import UniqueCFT.Lattice.FiniteArm.Loss
public import UniqueCFT.Lattice.Inner.Saturation.Fixed
import Mathlib.Tactic.Linarith

/-! Restoring the omitted part at a fixed positive arm length. Concavity
costs at most a factor of the length above one. This argument does not
control the initial slope of the omitted cap. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open MeasureTheory Set Filter Real Loop
open Entropy.Sweep Entropy.Sweep.Inner Entropy.Sweep.Inner.Saturation
open QFTModel.Ising3D (CriticalState)
open scoped Topology

variable {ν : CriticalState} {α p C η δ K a b y e : ℝ}
    {m : ℝ → ℂ → ℝ} {ε t : ℕ → ℝ}

theorem Horizontal.unit_nonneg (h : Horizontal m e) (ν : CriticalState) (t : ℝ) :
    0 ≤ unitLoss ν m t := by
  rw [h.unit_complement ν]
  exact (h.complement.arm ν t).limit_nonneg zero_le_one

theorem Horizontal.complement_bound (h : Horizontal m e) (ν : CriticalState)
    (ha : 0 < a) (t : ℝ) :
    cutArm ν (fun r z => 1 - m r z) a t ≤ max a 1 * unitLoss ν m t := by
  rw [h.unit_complement ν]
  have hg := h.complement.arm ν t
  rcases le_total a 1 with h₁|h₁
  · rw [max_eq_right h₁,one_mul]
    exact hg.limit_mono ha.le zero_le_one h₁
  · rw [max_eq_left h₁,mul_comm]
    have he := ratio_antitone hg.limit_concave hg.limit_zero.ge zero_lt_one ha h₁
    simp only [div_one,div_le_iff₀ ha] at he
    exact he

theorem Horizontal.excess_loss (h : Horizontal m e) (ν : CriticalState)
    (ha : 0 < a) (t : ℝ) :
    |excess (planeEntropy ν) (exp t) (a*exp t) - cutArm ν m a t| ≤
      max a 1 * unitLoss ν m t := by
  rw [← armLimit_split (planeStripEntropy ν) (exp_pos t) h.valid
      (h.invariant _ (exp_pos t)) ha.le,cutArm,add_sub_cancel_left,
    abs_of_nonneg ((h.complement.arm ν t).limit_nonneg ha.le)]
  exact h.complement_bound ν ha t

theorem Horizontal.contact_loss (h : Horizontal m e) (ν : CriticalState)
    (ha : 0 < a) (hb : 0 < b) (t : ℝ) :
    |contact (planeEntropy ν) (exp t) (b*exp t) (a*exp t) -
      relativeContact (planeEntropy ν) (exp t) (m (exp t)) a b| ≤
        max a 1 * unitLoss ν m t := by
  have hg := h.complement.arm ν t
  rw [← weightedContact_split (planeEntropy_siteBound ν) h.valid,relativeContact,
    add_sub_cancel_left]
  exact (abs_of_nonneg (hg.nonneg a b ha.le hb.le)).trans_le (
    (hg.le_limit ha.le hb.le).trans (h.complement_bound ν ha t))

/-- Closing apertures on an arbitrary bounded retained sequence pay no
unit-arm loss. No convergence rate for the field law is involved. -/
theorem PolygonLoss.vanish (h : PolygonLoss ν α p C η δ K)
    (hδ : 0 < δ) (hK : 0 ≤ K) (hr : Reserve p C η) (hα : 0 < α)
    (hε : ∀ j, ε j ∈ Ioc 0 η) (he : Tendsto ε atTop (𝓝 0))
    (hb : ∀ᶠ j in atTop, retainedReading ν α p C (ε j) (t j) ≤ y) :
    Tendsto (fun j => smooth α (unitLoss ν (retainedMask p C (ε j))) (t j)) atTop (𝓝 0) := by
  have hz := ((he.rpow_const (Or.inr hδ.le)).const_mul K).mul_const (1 + 2*y)
  rw [Real.zero_rpow hδ.ne',mul_zero,zero_mul] at hz
  refine squeeze_zero' (.of_forall fun j =>
    smooth_nonneg hα ((hr.retained (hε j)).unit_nonneg ν) _) ?_ hz
  filter_upwards [hb] with j hj
  apply (h _ (hε j) _).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg hK (Real.rpow_nonneg (hε j).1.le _))
  exact add_le_add_right ((hr.base_le ν hα (hε j) (t j)).trans
    (mul_le_mul_of_nonneg_left hj zero_le_two)) _

end UniqueCFT.Selection.FiniteArm
end
