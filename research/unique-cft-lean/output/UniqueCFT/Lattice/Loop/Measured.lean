module

public import UniqueCFT.Entropy.Loop.Wing
public import UniqueCFT.Lattice.Strip.Critical

/-! The moving circular cap on the critical Ising plane. The full
angular first variation and the fixed-cutoff entropy balance are
theorems about actual sampled lattice regions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTModel.Ising3D MeasureTheory Set Real
open Entropy.Sweep Entropy.Sweep.ArcLoop UniqueCFT.Geometry

variable (ν : CriticalState) {N R r β : ℝ}

/-- The physical loop, measured entirely on the critical state. -/
def planeLoop (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2 * R) : LoopSweep ℂ :=
  measureLoop (planeStripEntropy ν) (Gap.scaled hn hr hg)

theorem planeLoop_derivative (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2 * R) :
    ∀ᵐ θ ∂volume.restrict (uIoc (3 * angleWidth) (4 * angleWidth)),
      deriv (planeLoop ν hn hr hg).entropy.F θ =
        ((planeLoop ν hn hr hg).pressure θ).speed N R r :=
  (planeLoop ν hn hr hg).derivative

theorem planeLoop_controlled (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2 * R) :
    (planeLoop ν hn hr hg).Controlled :=
  measureLoop_controlled (planeStripEntropy ν) (Gap.scaled hn hr hg) (by linarith) hr

theorem planeLoop_admissible (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2 * R)
    (hb : 0 ≤ β) (hp : β ≤ π) : (planeLoop ν hn hr hg).Admissible β :=
  measureLoop_admissible (planeStripEntropy ν) (Gap.scaled hn hr hg) hb hp

/-- The auxiliary references I, J, H are arbitrary in this equation.
It is the original loop balance at a fixed mesh and cutoff. -/
theorem planeLoop_balanced (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2 * R)
    (hb : 0 ≤ β) (hp : β ≤ π) (I J H : ℝ) :
    ((planeLoop ν hn hr hg).read (planeLoop_admissible ν hn hr hg hb hp) I J H).Balanced :=
  (planeLoop ν hn hr hg).balanced _ _ _ _

variable {I : ℝ → ℝ → ℝ → ℝ}

/-- Add a physical opposite-sign reference to the actual loop. -/
def planeWing (q : UpperContact I) : SingleWing ℂ :=
  q.sample (planeStripEntropy ν) (planeStripRate_bounded ν)

theorem planeWing_placed (q : UpperContact I) {t : ℝ} {z : ℝ × ℝ}
    (hn : q.side.N = exp t) (hβ : q.side.β = β) (hR : q.R = exp z.1) (hr : q.side.s = exp z.2) :
    (planeWing ν q).Placed (planeEntropy ν) I β t z :=
  q.placed (planeStripEntropy ν) (planeStripRate_bounded ν) hn hβ hR hr

theorem planeWing_potential (q : UpperContact I) :
    (planeWing ν q).potential =
      loopProfile (planeEntropy ν) I (log (q.side.N * q.R), log (q.side.N * q.side.s)) q.side.β :=
  q.potential (planeStripEntropy ν) (planeStripRate_bounded ν)

end UniqueCFT
end
