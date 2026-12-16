module

public import UniqueCFT.Entropy.SweepResult
public import UniqueCFT.Geometry.LoopDisk

/-! Disk, pair, and straight-contact readings in logarithmic time.
These definitions use only the lattice sweep and strip entropy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real MeasureTheory Filter Set
open scoped Topology

variable {S : Finset Site → ℝ} {b : ℝ}

/-- Remainder of the disk entropy after subtracting the perimeter. -/
def diskLog (S : Finset Site → ℝ) (t : ℝ) : ℝ :=
  diskRemainder S (exp t)

/-- X, the lattice pair signal at separation 2 exp(t). -/
def pairLog (S : Finset Site → ℝ) (t : ℝ) : ℝ := exp t * stripGap S (2 * exp t)

/-- Y, the straight first slope times the physical lattice radius. -/
def straightLog (S : Finset Site → ℝ) (t : ℝ) : ℝ := exp t * contactRate S (exp t)

namespace StripEntropy

theorem contact_nonneg_at (h : StripEntropy S b) {r : ℝ} (hr : 0 < r) :
    0 ≤ contactRate S r := (h.straightSweep hr).nonneg

theorem straight_nonneg (h : StripEntropy S b) (t : ℝ) : 0 ≤ straightLog S t :=
  mul_nonneg (exp_pos t).le (h.contact_nonneg_at (exp_pos _))

theorem straight_le (h : StripEntropy S b) (t : ℝ) :
    straightLog S t ≤ 2 * b * (exp t) ^ 2 := by
  have hr := exp_pos t
  have h₁ := stripRate_nonneg h.submod h.translate h.nonneg h.site (mul_pos two_pos hr).le
  have h₂ := (le_abs_self _).trans (rootMean_abs_le h.site (exp t))
  unfold straightLog contactRate
  linarith only [mul_nonneg hr.le h₁, mul_le_mul_of_nonneg_left h₂ (sq_nonneg (exp t))]

end StripEntropy
end UniqueCFT.Entropy.Sweep
end
