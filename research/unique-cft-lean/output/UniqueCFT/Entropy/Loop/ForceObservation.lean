module

public import UniqueCFT.Entropy.Loop.ForceFamily
public import UniqueCFT.Entropy.Loop.ForceWork
public import UniqueCFT.Entropy.Repair.Moment
public import UniqueCFT.Entropy.Loop.Time
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every scalar of a single-wing sample, in terms of the two physical
radii, the lattice scale, and the common opening. The transfer error
compares two explicit pressure integrals on the same angular range. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Set Real MeasureTheory Filter Geometry ArcLoop

def capUpper (S : Finset Site → ℝ) (N R r β : ℝ) :=
  angleAverage (fun ψ => ∫ φ in Ioc 0 (β / 2), capSample S N R r id ψ φ)

def anchorCost (S : Finset Site → ℝ) (N R r β : ℝ) :=
  (R+r) * |capUpper S N R r β - moment S N r R β sin|

def diskForce (S : Finset Site → ℝ) (x y β : ℝ) :=
  (diskRemainder S x + diskRemainder S y) / 2 + π * ((x + y) * force S x y β)

/-- Six scalar readings used before taking the time convolution. -/
structure Physical (q : SingleWing ℂ) (S : Finset Site → ℝ) (N R r β : ℝ) : Prop where
  potential : q.potential = diskForce S (N*R) (N*r) β
  separated : q.separated = separation S (N*R) (N*r)
  gap : q.gap = diskRemainder S (N*r) - diskRemainder S (N*(R+2*r))
  straight : q.straight = straightLog S (log (N*r))
  anchor : q.anchor = anchorCost S N R r β
  work : q.work = payment S (N*r) (N*R) β

variable {S : Finset Site → ℝ} {M N R r η β : ℝ}

theorem physical (h : StripEntropy S M) (hs : BddAbove (stripRate S '' Ioi 0))
    (g : Balance S η) (he : ExteriorDecay S) (hn : 0 < N)
    (hr : 0 < r) (hR : 0 < R) (hb : β ∈ Ioc 0 η)
    (h₁ : r ≤ 2*R) (h₂ : R ≤ 2*r) :
    Physical ((upper h g he hn hr hR hb h₁ h₂).sample h hs) S N R r β := by
  let q := upper h g he hn hr hR hb h₁ h₂
  have hp := hb.2.trans_lt g.angle
  constructor
  · rw [q.potential h hs]
    simp only [q, upper, tail, loopProfile, diskLog, exp_log (mul_pos hn hR),
      exp_log (mul_pos hn hr), diskForce, mul_assoc]
  · change (actual S (Gap.scaled hn hr h₁)).separated = _
    simp only [LoopEntropy.separated, actual]
    rw [planeReading_ring h.site (mul_pos hn hR) (mul_pos hn hr),
      mutualInfo, planeReading_eq (window_loopQuarter _ _ _),
      planeReading_eq (window_loopQuarter _ _ _),
      planeReading_eq ((window_loopQuarter _ _ _).union (window_loopQuarter _ _ _))]
    rfl
  · change diskRemainder S (N*r) -
      (Repair.loop h hn hr h₁ hb.1.le hp.le (force S) 0).bx = _
    rw [Repair.loop_outer]
  · change N*r*contactRate S (N*r) = _
    rw [straightLog, exp_log (mul_pos hn hr)]
  · change (R+r) * |angleAverage (fun ψ =>
        ∫ φ in (0 : ℝ)..(β/2), capSample S N R r id ψ φ) -
      (wedge h hn hr R hb.1 hp).reference| = _
    simp only [anchorCost, capUpper, wedge_reference, intervalIntegral.integral_of_le
      (half_pos hb.1).le, moment, density]
  · exact tail_payment h hn hr R hb.1 hp

end UniqueCFT.Entropy.Sweep.Shoulder
end
