module

public import UniqueCFT.Entropy.Loop.Separate
public import UniqueCFT.Entropy.Loop.Lattice

/-! Identification of the geometric loop reading with the averaged
lattice entropy. Boundary conventions for the inner disk disappear
under the common displacement average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Entropy Entropy.Sweep MeasureTheory Metric Set

variable {S : Finset Site → ℝ} {b C d R r : ℝ}

/-- Physical sets are sampled using the same orientation and cell law
as the disk and strip calculations. -/
def planeReading (S : Finset Site → ℝ) : Set ℂ → ℝ := placedEntropy law position S

theorem planeReading_pure (S : Finset Site → ℝ) (A : Set ℂ) :
    planeReading S Aᶜ = planeReading S A :=
  placedEntropy_pure law position S A

theorem planeReading_eq {A : Set ℂ} (ha : Window A) :
    planeReading S A = average S A := by
  unfold planeReading placedEntropy Sweep.average
  apply integral_congr_ae
  filter_upwards with u
  rw [fromFinite.finite (finite_sites ha.bounded u), sites, dite_eq_left ha.bounded]

theorem planeReading_inner (hb : SiteBound S b) (hR : 0 < R) :
    planeReading S (closedBall 0 R) = diskCost S R := by
  rw [planeReading_eq (window_closedBall _ _), diskCost]
  symm
  apply average_eq_of_inclusion_area hb (window_ball _ _) (window_closedBall _ _)
    ball_subset_closedBall
  rw [area_ball _ hR.le, area_closedBall _ hR.le]

theorem planeReading_ring (hb : SiteBound S b) (hR : 0 < R) (hr : 0 < r) :
    mutualInfo (planeReading S) (closedBall 0 R) (ball 0 (R + 2 * r))ᶜ =
      exteriorCost S (ball 0 R) (ball 0 (R + 2 * r)) := by
  have hu := window_ball (0 : ℂ) (R + 2 * r)
  have hs : closedBall (0 : ℂ) R ⊆ ball 0 (R + 2 * r) :=
    closedBall_subset_ball (by linarith)
  have he : closedBall (0 : ℂ) R ∪ (ball 0 (R + 2 * r))ᶜ =
      (ball 0 (R + 2 * r) \ closedBall 0 R)ᶜ := by
    ext
    simp only [mem_union, mem_compl_iff, mem_sdiff]
    tauto
  rw [mutualInfo, planeReading_inner hb hR, he, planeReading_pure, planeReading_pure,
    planeReading_eq hu, planeReading_eq (hu.sdiff (window_closedBall _ _)), exteriorCost, diskCost]
  congr 1
  apply average_eq_of_inclusion_area hb (hu.sdiff (window_closedBall 0 R))
    (hu.sdiff (window_ball 0 R)) (sdiff_subset_sdiff_right ball_subset_closedBall)
  rw [measureReal_sdiff hs measurableSet_closedBall hu.bounded.measure_lt_top.ne,
    measureReal_sdiff (ball_subset_closedBall.trans hs) measurableSet_ball hu.bounded.measure_lt_top.ne,
    area_ball _ hR.le, area_closedBall _ hR.le]

namespace LoopEntropy

/-- The conjugate disks and opposite short segments at lattice radii
R and r. The inner disk is closed so that the gap cover is exact. -/
structure Placed (q : LoopEntropy ℂ) (S : Finset Site → ℝ) (R r : ℝ) : Prop where
  entropy : q.S = planeReading S
  inside : q.inside = closedBall 0 R
  outside : q.outside = (ball 0 (R + 2 * r))ᶜ
  upper : q.U = loopQuarter R r 1
  lower : q.V = loopQuarter R r (-1)

variable {q : LoopEntropy ℂ}

theorem Placed.info (p : q.Placed S R r)
    (hd : DiskExterior S C d) (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hR : 0 < R) (hr : 0 < r) (hl : r ≤ 2 * R) (hu : R ≤ 2 * r) :
    q.separated ≤ 2 * separatorBound b C d := by
  rw [separated, p.entropy, p.inside, p.outside, p.upper, p.lower, planeReading_ring h.site hR hr,
    mutualInfo, planeReading_eq (window_loopQuarter _ _ _), planeReading_eq (window_loopQuarter _ _ _),
    planeReading_eq ((window_loopQuarter _ _ _).union (window_loopQuarter _ _ _))]
  exact hd.loop_bound h he hR hr hl hu

end LoopEntropy
end UniqueCFT.Geometry
end
