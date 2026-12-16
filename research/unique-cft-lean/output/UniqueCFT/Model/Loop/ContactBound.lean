module

public import UniqueCFT.Model.Loop.ContactTerm
public import UniqueCFT.Entropy.Loop.Column.Mutual
public import UniqueCFT.Lattice.Pinned.Disk
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform domination of the angular contact on the physical window.
Only the conditional readings need an additional upper estimate. The
ordinary terms use the critical plane disk estimate, uniformly down to
the lattice spacing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open UniqueCFT.Geometry Set Metric

variable {S : Finset Site → ℝ} {s R r b C d K : ℝ}

theorem sampled_ordinary_bound (h : StripEntropy S b)
    (he : ExteriorMonotone S) (hd : DiskExterior S C d)
    (hs : 0 < s) (hR : R ∈ Icc (1/4 : ℝ) 6) (hr : r ∈ Icc (1/4 : ℝ) 6)
    (hl : r ≤ 2*R) :
    ‖sampledQuarter S s R r + sampledRing S s R r‖ ≤ 2 * separatorBound b C d := by
  have hR' : 0 < R := by linarith only [hR.1]
  have hr' : 0 < r := by linarith only [hr.1]
  have h₁ := mul_pos hs hR'
  have h₂ := mul_pos hs hr'
  have h₃ := add_pos h₁ h₂
  have h₄ : s*r ≤ 2*(s*R) := by
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hl hs.le
  have h₅ : s*R ≤ 172*(2*(s*r)) := by
    rw [mul_left_comm (172:ℝ) 2, mul_left_comm (172:ℝ) s, mul_left_comm (2:ℝ) s]
    exact mul_le_mul_of_nonneg_left (by linarith only [hR.2,hr.1]) hs.le
  rw [sampledQuarter_eq S hs (add_pos hR' hr'),sampledRing_eq S hs,mutualInfo,
    planeReading_eq (window_loopQuarter _ _ _),planeReading_eq (window_loopQuarter _ _ _),
    planeReading_eq ((window_loopQuarter _ _ _).union (window_loopQuarter _ _ _)),← mutualCost]
  have hn := Column.mutual_nonneg h.submod h.nonneg (window_loopQuarter (s*R) (s*r) 1)
    (window_loopQuarter (s*R) (s*r) (-1))
  have hn' := h.exterior_nonneg (window_ball 0 (s*R)) (window_ball 0 (s*R + 2*(s*r)))
    (ball_subset_ball (le_add_of_nonneg_right (mul_nonneg two_pos.le h₂.le)))
  rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg hn hn'),two_mul (separatorBound _ _ _)]
  exact add_le_add ((LoopQuarter.mutual_le he h.translate h₃ h₄).trans
    (hd.comparable h (by positivity) (by positivity) (by linarith)))
    (hd.comparable h h₁ (mul_pos two_pos h₂) h₅)

def contactMajorant (b C d K : ℝ) :=
  2 * separatorBound b C d + K + 2 * ∑ j ∈ Finset.Ico (4 : ℕ) 12, ‖12-(j:ℝ)‖ * K

theorem ContactBound.norm (hk : ContactBound S s R r K)
    (h : StripEntropy S b) (he : ExteriorMonotone S) (hd : DiskExterior S C d)
    (hs : 0 < s) (hR : R ∈ Icc (1/4 : ℝ) 6) (hr : r ∈ Icc (1/4 : ℝ) 6)
    (hl : r ≤ 2*R) : ‖sampledContact S s R r‖ ≤ contactMajorant b C d K := by
  have hg : 0 ≤ sampledGap S s R r := by
    rw [sampledGap_eq S hs]
    exact pair_nonneg h.submod (window _ _ _ _) (window _ _ _ _)
  have ht (j : ℕ) : 0 ≤ sampledStep S s R r j := by
    rw [sampledStep_eq S hs]
    exact piece_nonneg h.submod _ _ _
  unfold sampledContact contactMajorant
  apply (norm_sub_le _ _).trans
  refine add_le_add ((norm_sub_le _ _).trans (add_le_add
    (sampled_ordinary_bound h he hd hs hR hr hl) ?_)) ?_
  · exact (Real.norm_of_nonneg hg).trans_le hk.gap
  rw [norm_mul,Real.norm_of_nonneg two_pos.le]
  apply mul_le_mul_of_nonneg_left _ two_pos.le
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j hj => ?_
  rw [norm_mul,Real.norm_of_nonneg (ht j)]
  exact mul_le_mul_of_nonneg_left (hk.step j hj) (norm_nonneg _)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
