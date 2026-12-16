module

public import UniqueCFT.Entropy.Loop.Measured

/-! Endpoint convention for the original loop. The forces on the two
contacts use the pairs (R,r) and (R+2r,R) respectively. Only the latter
appears in the endpoint potential. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Sweep Sweep.ArcLoop MeasureTheory Metric Real

variable {S : Finset Site → ℝ} {M N R r β : ℝ}

def loop (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I : ℝ → ℝ → ℝ → ℝ) (H : ℝ) : LoopMeasurement :=
  (measureLoop h (Gap.scaled hn hr hg)).read
    (measureLoop_admissible h (Gap.scaled hn hr hg) hb hp)
    (N * I (N*R) (N*r) β) (N * I (N*(R+2*r)) (N*R) β) H

theorem loop_balance (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I : ℝ → ℝ → ℝ → ℝ) (H : ℝ) :
    (loop h hn hr hg hb hp I H).Balanced :=
  (measureLoop h (Gap.scaled hn hr hg)).balanced _ _ _ _

theorem loop_inner (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I : ℝ → ℝ → ℝ → ℝ) (H : ℝ) :
    (loop h hn hr hg hb hp I H).bR = diskRemainder S (N*R) := by
  have hR : 0 < R := by linarith
  simp only [loop, LoopSweep.read, measureLoop, actual, planeReading_inner h.site (mul_pos hn hR),
    LoopSweep.cost, diskRemainder]
  ring

theorem loop_outer (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I : ℝ → ℝ → ℝ → ℝ) (H : ℝ) :
    (loop h hn hr hg hb hp I H).bx = diskRemainder S (N*(R+2*r)) := by
  simp only [loop, LoopSweep.read, measureLoop, actual, compl_compl, planeReading_eq (window_ball _ _),
    LoopSweep.cost, diskRemainder, diskCost, mul_add, mul_left_comm N 2]
  ring

theorem loop_potential (h : StripEntropy S M) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I : ℝ → ℝ → ℝ → ℝ) (H : ℝ)
    {z : ℝ × ℝ} (hx : exp z.1 = N*(R+2*r)) (hy : exp z.2 = N*R) :
    (loop h hn hr hg hb hp I H).read.potential / 2 = loopProfile S I z β := by
  rw [LoopMeasurement.half_potential, loop_inner, loop_outer, loopProfile, diskLog, diskLog, hx, hy]
  change (diskRemainder S (N*R) + diskRemainder S (N*(R+2*r))) / 2 +
    π * (R+2*r+R) * (N * I (N*(R+2*r)) (N*R) β) = _
  ring

end UniqueCFT.Entropy.Repair
end
