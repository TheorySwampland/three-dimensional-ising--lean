module

public import UniqueCFT.Entropy.Loop.Placement
public import UniqueCFT.Entropy.Loop.Small

/-! A physical loop measured on a log-radius test. The lattice force
I takes the inner disk radius followed by the active radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Real Metric

/-- The raw angular potential, with the time parameter incorporated
in both log-radius coordinates. -/
def Entropy.Sweep.loopProfile (S : Finset Site → ℝ) (I : ℝ → ℝ → ℝ → ℝ)
    (z : ℝ × ℝ) (β : ℝ) : ℝ :=
  (diskLog S z.1 + diskLog S z.2) / 2 + π * (exp z.1 + exp z.2) * I (exp z.1) (exp z.2) β

namespace Geometry.SingleWing

/-- A full identification of the sample at log-time t. All length
changes use the same scale exp t. -/
structure Placed (q : SingleWing ℂ) (S : Finset Site → ℝ) (I : ℝ → ℝ → ℝ → ℝ)
    (β t : ℝ) (z : ℝ × ℝ) : Prop where
  geometry : q.loop.entropy.Placed S (q.loop.N * q.loop.R) (q.loop.N * q.loop.r)
  scale : q.loop.N = exp t
  same : q.side.N = q.loop.N
  strip : 2 * q.loop.τ = stripCeiling S
  angle : q.side.β = β
  first : q.loop.R = exp z.1
  second : q.loop.r = exp z.2
  sector : q.loop.r ≤ 2 * q.loop.R
  small : q.br = diskRemainder S (q.loop.N * q.loop.r)
  slope : q.side.slope = contactRate S (q.side.N * q.side.s)
  force : q.side.force = q.side.N * I (q.loop.N * q.loop.R) (q.loop.N * q.loop.r) β

namespace Placed

variable {q : SingleWing ℂ} {S : Finset Site → ℝ} {I : ℝ → ℝ → ℝ → ℝ}
    {β t b C d : ℝ} {z : ℝ × ℝ}

theorem positive (p : q.Placed S I β t z) : 0 < q.loop.N := p.scale.symm ▸ exp_pos t

theorem matched (p : q.Placed S I β t z) : q.Matched S t := by
  refine ⟨p.scale, p.same, p.strip, ?_, ?_, p.slope⟩
  · rw [p.geometry.entropy, p.geometry.outside, compl_compl, planeReading_eq (window_ball _ _),
      mul_add, mul_left_comm q.loop.N 2]
    rfl
  · rw [p.small, diskRemainder, LoopSweep.cost, ← p.strip]
    ring

theorem aligned (p : q.Placed S I β t z) (h : StripEntropy S b)
    {c : ℝ} (hc : exp z.2 ≤ c) : q.Aligned S t c := by
  refine ⟨p.matched, ?_, p.second.trans_le hc⟩
  rw [p.geometry.entropy, p.geometry.inside]
  exact planeReading_inner h.site (mul_pos p.positive q.sector.1)

theorem info (p : q.Placed S I β t z) (h : StripEntropy S b)
    (hd : DiskExterior S C d) (he : ExteriorMonotone S) :
    q.separated ≤ 2 * separatorBound b C d :=
  p.geometry.info hd h he (mul_pos p.positive q.sector.1) (mul_pos p.positive q.radius_pos)
    (by rw [mul_left_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left p.sector p.positive.le)
    (by rw [mul_left_comm (2 : ℝ)]; exact mul_le_mul_of_nonneg_left q.sector.2 p.positive.le)

theorem potential (p : q.Placed S I β t z) (h : StripEntropy S b) :
    q.potential = loopProfile S I (t + z.1, t + z.2) β := by
  rw [(p.aligned h le_rfl).potential_eq, p.force, p.first, p.second, p.same, p.scale]
  simp only [log_exp, loopProfile, exp_add]
  ring

end Placed
end Geometry.SingleWing
end UniqueCFT
end
