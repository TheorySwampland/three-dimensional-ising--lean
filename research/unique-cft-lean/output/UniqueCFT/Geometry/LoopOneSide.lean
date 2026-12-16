module

public import UniqueCFT.Geometry.ArcWedge
public import UniqueCFT.Geometry.LoopReading

/-! One-sided estimate from a single upper joint. No small-angle limit,
two-scale repair, or lower-joint transfer is used in this bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Real MeasureTheory Set

namespace SineWedge

/-- Positivity of the isolated wedge deficit. -/
def Positive (s : SineWedge) : Prop := ∀ φ ∈ Icc 0 (s.β / 2), 0 ≤ s.e φ

theorem near_le {s : SineWedge} (h : s.Positive) :
    s.near ≤ s.reference := by
  rw [s.reference_eq]
  apply le_add_of_nonneg_left
  apply mul_nonneg (mul_nonneg (sq_nonneg _) s.s_pos.le)
  apply intervalIntegral.integral_nonneg (half_pos s.β_pos).le
  intro φ hφ
  exact mul_nonneg (sin_nonneg_of_nonneg_of_le_pi hφ.1
    (hφ.2.trans ((half_le_self s.β_pos.le).trans s.β_lt.le))) (h φ hφ)

theorem work_nonneg (s : SineWedge) : 0 ≤ s.work := by
  have h := (mul_nonneg (mul_nonneg s.s_pos.le s.β_pos.le)
    (abs_nonneg _)).trans s.toArcTail.truncation
  linarith only [h]

/-- Pointwise precursor of (4). The error is the absolute cost of changing
the real graph to the reference, plus the discarded work. -/
theorem force_bound {s : SineWedge} (h : s.Positive) (L : ℝ) :
    s.force - L ≤ |L - s.reference| + 4 * s.work / (s.s * s.β) := by
  have ht : |s.force - s.near| ≤ 4 * s.work / (s.s * s.β) := by
    rw [le_div_iff₀ (mul_pos s.s_pos s.β_pos), mul_comm]
    exact s.toArcTail.truncation
  linarith only [near_le h, (le_abs_self _).trans ht, neg_le_abs (L - s.reference)]

/-- Multiplication by d = R+r costs at most three physical radii
on the original sector R/r ≤ 2. -/
theorem weighted_bound {s : SineWedge} (h : s.Positive) (L : ℝ)
    {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 3 * s.s) :
    d * (s.force - L) ≤ d * |L - s.reference| + 12 * (s.work / s.β) := by
  have hp := s.s_pos.ne'
  have hb := s.β_pos.ne'
  have he : 3 * s.s * (4 * s.work / (s.s * s.β)) = 12 * (s.work / s.β) := by
    field_simp
    ring
  apply (mul_le_mul_of_nonneg_left (force_bound h L) hd).trans
  rw [mul_add, ← he]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hu
    (div_nonneg (mul_nonneg (by norm_num) s.work_nonneg) (mul_pos s.s_pos s.β_pos).le))

end SineWedge

namespace LoopMeasurement

/-- The original two-radius potential H, with the smaller disk term
at r rather than the repaired disk term at x = R + 2r. -/
def original (p : LoopMeasurement) (br : ℝ) : ℝ :=
  (p.bR + br) / 2 + π * p.read.inner

theorem original_eq {p : LoopMeasurement} (h : p.Balanced) (br : ℝ) :
    p.original br = (p.J - p.P) / 2 + (br - p.bx) / 2 +
      π * (2 * p.read.bulk - p.read.lower + (p.read.inner - p.read.upper)) := by
  have he := balance_zero h
  simp only [LoopReading.balance, read] at he
  simp only [original, read]
  linarith only [he]

/-- The straight reading Y controls the bulk when the subtracted
pair reading X is nonnegative. -/
theorem bulk_bound {p : LoopMeasurement} {Y X : ℝ}
    (hr : 0 < p.r) (hd : 0 ≤ p.R + p.r) (hu : p.R ≤ 2 * p.r) (hx : 0 ≤ X) (hy : 0 ≤ Y)
    (he : 2 * p.r * p.bulk = Y - X) : 2 * p.read.bulk ≤ 3 * Y := by
  have h := mul_le_mul_of_nonneg_left (show Y - X ≤ Y by linarith) hd
  rw [← he] at h
  apply le_of_mul_le_mul_left _ hr
  simp only [read]
  linarith only [h, mul_le_mul_of_nonneg_right hu hy]

/-- Single-contact upper estimate before the radius and time averages.
The constant in front of W/β is independent of the fixed angle. -/
theorem original_bound {p : LoopMeasurement} {s : SineWedge} {Y X : ℝ}
    (h : p.Balanced) (hr : 0 < p.r) (hd : 0 ≤ p.R + p.r) (hu : p.R ≤ 2 * p.r)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (he : 2 * p.r * p.bulk = Y - X)
    (hp : 0 ≤ p.P) (hl : 0 ≤ p.read.lower)
    (hs : s.Positive) (hm : s.s = p.r) (hi : p.inner = s.force) (br : ℝ) :
    p.original br ≤ p.J / 2 + (br - p.bx) / 2 + 3 * π * Y +
      π * ((p.R + p.r) * |angleAverage p.upper - s.reference|) + 12 * π * (s.work / s.β) := by
  have ht : p.read.inner - p.read.upper ≤
      (p.R + p.r) * |angleAverage p.upper - s.reference| + 12 * (s.work / s.β) := by
    simp only [read, hi, ← mul_sub]
    exact SineWedge.weighted_bound hs _ hd (by linarith)
  rw [original_eq h]
  linarith only [hp, mul_le_mul_of_nonneg_left ht pi_pos.le,
    mul_le_mul_of_nonneg_left (bulk_bound hr hd hu hx hy he) pi_pos.le, mul_nonneg pi_pos.le hl]

end LoopMeasurement
end UniqueCFT.Geometry
end
