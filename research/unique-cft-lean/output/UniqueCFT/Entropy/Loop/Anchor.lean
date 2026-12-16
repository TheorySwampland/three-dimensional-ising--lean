module

public import UniqueCFT.Entropy.Loop.Average
public import UniqueCFT.Entropy.Loop.Marginal

/-! Lattice inputs for the one-sided estimate. The assumed graph-change
cost at the upper joint is charged to a finite straight arm. The bound
uses the average slope over a logarithmic radius window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.SingleWing

open Entropy Entropy.Sweep Real MeasureTheory Set Filter

variable {X : Type*} {S : Finset Site → ℝ} {t : ℝ}

/-- Identify the disk terms and the upper side with the same lattice
entropy and the same time t. -/
structure Matched (q : SingleWing X) (S : Finset Site → ℝ) (t : ℝ) : Prop where
  scale : q.loop.N = exp t
  same : q.side.N = q.loop.N
  strip : 2 * q.loop.τ = stripCeiling S
  outer : q.loop.entropy.S q.loop.entropy.outsideᶜ =
    diskCost S (q.loop.N * (q.loop.R + 2 * q.loop.r))
  inner : q.br = diskCost S (q.loop.N * q.loop.r) - q.loop.cost q.loop.r
  slope : q.side.slope = contactRate S (q.side.N * q.side.s)

variable {q : SingleWing X}

theorem radius_pos (q : SingleWing X) : 0 < q.loop.r := q.radius ▸ q.side.s_pos

theorem Matched.gap_eq (h : q.Matched S t) :
    q.gap = diskLog S (t + log q.loop.r) -
      diskLog S (t + log (q.loop.R + 2 * q.loop.r)) := by
  have hx : 0 < q.loop.R + 2 * q.loop.r := by linarith [q.radius_pos, q.sector.1]
  simp only [gap, read, LoopSweep.read, LoopSweep.cost, h.inner, h.outer,
    diskLog, diskRemainder, exp_add, exp_log q.radius_pos, exp_log hx, h.scale, ← h.strip]
  ring

theorem Matched.straight_eq (h : q.Matched S t) :
    q.straight = straightLog S (t + log q.loop.r) := by
  rw [straight, h.slope, straightLog, exp_add, exp_log q.radius_pos, h.same, h.scale, q.radius]

theorem work_nonneg (q : SingleWing X) : 0 ≤ q.work :=
  div_nonneg q.side.work_nonneg q.side.β_pos.le

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a b c K U E D J L : ℝ} {p : Ω → SingleWing X}

/-- A single bounded radius marginal, the upper-joint graph estimate,
and the two separated informations. All use the same angular cutoff. -/
structure Anchor (μ : Measure Ω) (p : Ω → SingleWing X) (S : Finset Site → ℝ)
    (a c t E D J L : ℝ) : Prop where
  average : Average μ p
  matched : ∀ᵐ u ∂μ, (p u).Matched S t
  radius : AEMeasurable (fun u => (p u).loop.r) μ
  density : Measure.map (fun u => (p u).loop.r) μ ≤ ENNReal.ofReal D • volume.restrict (Ioc a c)
  info : ∀ᵐ u ∂μ, (p u).separated ≤ J
  transfer : (∫ u, (p u).anchor ∂μ) ≤
    E * (1 + ∫ r in a..c, excess S (exp t * r) (L * exp t))

/-- Unsmeared fixed-angle estimate, in terms of the raw logarithmic
window and the weighted work. -/
theorem Anchor.upper [IsProbabilityMeasure μ] (hu : Anchor μ p S a c t E D J L)
    (h : LogEstimate S b K U)
    (ha : 0 < a) (hc : a ≤ c) (hE : 0 ≤ E) (hD : 0 ≤ D) (hL : 0 ≤ L) :
    (∫ u, (p u).potential ∂μ) ≤
      (J + π * K * log 4) / 2 + π * E +
      π * (3 * D * c + E * L) * straightWindow S a c t +
      12 * π * ∫ u, (p u).work ∂μ := by
  have hg : ∀ᵐ u ∂μ, (p u).gap ≤ π * K * log 4 := by
    filter_upwards [hu.matched] with u hm
    rw [hm.gap_eq]
    exact h.disk_gap _ (p u).sector.1
      (p u).radius_pos (p u).sector.2
  have hy : (∫ u, (p u).straight ∂μ) ≤ D * c * straightWindow S a c t := by
    rw [integral_congr_ae (hu.matched.mono fun _ hm => hm.straight_eq)]
    exact h.entropy.marginal_bound ha hc t hu.radius hD hu.density
  have ht := hu.transfer.trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (h.entropy.arm_bound ha hc t hL)) hE)
  exact (hu.average.bound hu.info hg ht hy).trans_eq (by ring)

end UniqueCFT.Geometry.SingleWing
end
