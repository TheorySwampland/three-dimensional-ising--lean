module

public import UniqueCFT.Entropy.Loop.Control

/-! A one-sided physical sample needs only the two-wing force data and
the isolated wedge deficit. Its angular sweep, all disk terms, the
bulk pressure and the two scalar straight readings are then determined
on the same lattice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Real MeasureTheory Geometry ArcLoop

/-- The upper contact at scale side.N and physical radii R, side.s. -/
structure UpperContact (I : ℝ → ℝ → ℝ → ℝ) where
  side : ArcTail
  R : ℝ
  small : side.s ≤ 2 * R
  large : R ≤ 2 * side.s
  e : ℝ → ℝ
  isolated : IntervalIntegrable (fun φ => sin φ * e φ) volume 0 (side.β / 2)
  nonneg : ∀ φ ∈ Icc 0 (side.β / 2), 0 ≤ e φ
  force : side.force = side.N * I (side.N * R) (side.N * side.s) side.β

namespace UpperContact

variable {I : ℝ → ℝ → ℝ → ℝ} {S : Finset Site → ℝ} {M : ℝ}

theorem pos (q : UpperContact I) : 0 < q.R := by linarith [q.side.s_pos, q.small]

def wedge (q : UpperContact I) (S : Finset Site → ℝ) : SineWedge where
  toArcTail := q.side
  e := q.e
  slope := contactRate S (q.side.N * q.side.s)
  pair := stripGap S (2 * (q.side.N * q.side.s))
  isolated := q.isolated

theorem geometry (q : UpperContact I) :
    Gap (q.side.N * q.R + q.side.N * q.side.s) (q.side.N * q.side.s) :=
  Gap.scaled q.side.N_pos q.side.s_pos q.small

theorem bulk_eq (q : UpperContact I) (h : StripEntropy S M) :
    (q.wedge S).bulk = (measureLoop h q.geometry).bulk := by
  simp only [wedge, SineWedge.bulk, LoopSweep.bulk, measureLoop, contactRate, stripGap]
  ring

/-- All structural fields of the sample are consequences of the single
sweep construction and the two lattice rate identities. -/
def sample (q : UpperContact I) (h : StripEntropy S M)
    (hb : BddAbove (stripRate S '' Ioi 0)) : SingleWing ℂ where
  loop := measureLoop h q.geometry
  side := q.wedge S
  br := diskRemainder S (q.side.N * q.side.s)
  admissible := measureLoop_admissible h q.geometry q.side.β_pos.le q.side.β_lt.le
  radius := rfl
  sector := ⟨q.pos, q.large⟩
  bulk := q.bulk_eq h
  nonneg := ⟨(h.straightSweep q.geometry.pos).nonneg,
    stripGap_nonneg hb (mul_pos two_pos q.geometry.pos)⟩
  isolated := q.nonneg
  entropy := actual_positive h.submod q.geometry
  active := measureLoop_positive h q.geometry q.side.s_pos

/-- The only remaining label identifications are the four real-valued
scale parameters. -/
theorem placed (q : UpperContact I) (h : StripEntropy S M)
    (hb : BddAbove (stripRate S '' Ioi 0)) {β t : ℝ} {z : ℝ × ℝ}
    (hn : q.side.N = exp t) (hβ : q.side.β = β)
    (hR : q.R = exp z.1) (hr : q.side.s = exp z.2) :
    (q.sample h hb).Placed S I β t z := by
  refine ⟨actual_placed S q.geometry, hn, rfl, ?_, hβ, hR, hr, q.small, rfl, rfl, ?_⟩
  · change 2 * (stripCeiling S / 2) = _
    ring
  · rw [← hβ]
    exact q.force

theorem potential (q : UpperContact I) (h : StripEntropy S M)
    (hb : BddAbove (stripRate S '' Ioi 0)) :
    (q.sample h hb).potential =
      loopProfile S I (log (q.side.N * q.R), log (q.side.N * q.side.s)) q.side.β := by
  rw [log_mul q.side.N_pos.ne' q.pos.ne', log_mul q.side.N_pos.ne' q.side.s_pos.ne']
  exact (q.placed h hb (z := (log q.R, log q.side.s))
    (exp_log q.side.N_pos).symm rfl (exp_log q.pos).symm (exp_log q.side.s_pos).symm).potential h

end UpperContact
end UniqueCFT.Entropy.Sweep
end
