module

public import UniqueCFT.Entropy.Repair.Join.Range
public import UniqueCFT.Entropy.Loop.Splice.Cost
public import UniqueCFT.Entropy.Loop.Splice.Full
import Mathlib.Tactic.Linarith

/-! Both sides of each join are read in the same orientation
as the moving convex arc. A smaller pair of fixed tangent disks
can be used for the coarse estimate at a fixed aperture. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Join.Link

open Geometry Sweep Anchor Bend Set MeasureTheory Metric Real

variable {j : Link} {N R r a β φ ρ : ℝ} {g : Bend} {S : Finset Site → ℝ} {M : ℝ}

theorem Trapped.small (hj : j.Trapped a β) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r)
    (h₁ : r ≤ 2*R) (h₂ : R ≤ 2*r)
    (ht : g.T = N*j.total (R+r)) (hg : g.Opening β) (hi : N*|j.signed R r| ∈ g.interval)
    (hd : g.Reserve ρ) (hρ : ρ ≤ g.T/128) :
    g.Trap ρ (N*|j.signed R r|) (g.localAt (N*|j.signed R r|) ⁻¹' j.compared N R r a β) := by
  have hh := hj hn hR hr h₁ h₂ ht hg hi
  have hx : ball (pole ρ) ρ ⊆ ball (pole (g.T/128)) (g.T/128) :=
    fun _ hz => pole_mono hd.pos hz hρ
  exact ⟨hh.toCommon,hx.trans hh.inner,fun _ hz => hh.outer (hx hz)⟩

theorem Trapped.pressure (hj : j.Trapped a β) (hs : Submodular S) (hm : SiteBound S M)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (h₁ : r ≤ 2*R) (h₂ : R ≤ 2*r)
    (ht : g.T = N*j.total (R+r)) (hg : g.Opening β) (hi : N*|j.signed R r| ∈ g.interval)
    (hd : g.Reserve ρ) (hρ : ρ ≤ g.T/128) (hφ : φ ∈ Ioo 0 (β/2)) :
    |readAt S (j.compared N R r a β) (N*|j.signed R r|) β φ -
      readAt S (Shoulder.joint (N*|j.signed R r|) β (N*j.opposite R r) β) (N*|j.signed R r|) β φ| ≤
        g.cost ρ S (g.tip (N*|j.signed R r|) φ) := by
  have h := (hj.small hn hR hr h₁ h₂ ht hg hi hd hρ).compare (hg.joint_trap hd hi)
    hd hs hm hi (hg.tip_active hi hφ) (hg.tip_clock hi hφ)
  rw [Bend.reference,← local_read,← local_read,hg.tip_local (g.positive hi) hφ,
    show g.T-N*|j.signed R r| = N*j.opposite R r by
      rw [ht,j.total_eq hR hr,mul_add,add_sub_cancel_right]] at h
  exact h

theorem Trapped.cost_le (hj : j.Trapped a β) (hs : Submodular S) (hm : SiteBound S M)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (h₁ : r ≤ 2*R) (h₂ : R ≤ 2*r)
    (ht : g.T = N*j.total (R+r)) (hg : g.Opening β) (hi : N*|j.signed R r| ∈ g.interval)
    (hd : g.Reserve ρ) (hρ : ρ ≤ g.T/128) (ha : 0 ≤ a) :
    j.cost S N R r a β ≤ a * (j.total (R+r) * (N^2*|j.signed R r| *
      ∫ φ in Ioo 0 (β/2), g.cost ρ S (g.tip (N*|j.signed R r|) φ))) := by
  apply mul_le_mul_of_nonneg_left _ ha
  have hu : 0 < j.total (R+r) :=
    pos_of_mul_pos_right (ht ▸ g.total : 0 < N*j.total (R+r)) hn.le
  apply mul_le_mul_of_nonneg_left _ hu.le
  rw [mismatch,integral_Ioc_eq_integral_Ioo]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (sq_nonneg _) (abs_nonneg _))
  apply integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (g.tip_cost hm _ _)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with φ hφ
  exact hj.pressure hs hm hn hR hr h₁ h₂ ht hg hi hd hρ hφ

end UniqueCFT.Entropy.Repair.Join.Link
end
