module

public import UniqueCFT.Entropy.Loop.Anchor
public import UniqueCFT.Geometry.ArcWork

/-! Bounds outside the principal positive-time comparison. The
negative-time estimate uses only the ray and single-site bounds.
At all times a linear lower envelope controls the negative part of the
potential even without a comparison on the actual graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.SingleWing

open Real Entropy Entropy.Sweep Set

variable {X : Type*} {S : Finset Site → ℝ} {q : SingleWing X} {t b K U c : ℝ}

/-- Both disk terms come from the same entropy, with the physical
radii restricted to a common bounded sector. -/
structure Aligned (q : SingleWing X) (S : Finset Site → ℝ) (t c : ℝ) : Prop extends
    Matched q S t where
  inside : q.loop.entropy.S q.loop.entropy.inside = diskCost S (q.loop.N * q.loop.R)
  bound : q.loop.r ≤ c

theorem Aligned.potential_eq (h : Aligned q S t c) :
    q.potential = (diskLog S (t + log q.loop.R) + diskLog S (t + log q.loop.r)) / 2 +
      π * ((q.loop.R + q.loop.r) * q.side.force) := by
  simp only [potential, LoopMeasurement.original, read, LoopMeasurement.read, LoopSweep.read,
    LoopSweep.cost, h.inner, h.inside, diskLog, diskRemainder, exp_add, exp_log q.radius_pos,
    exp_log q.sector.1, h.scale, ← h.strip]
  ring

/-- Intercept for the lower envelope on radii at most 2c. -/
def intercept (S : Finset Site → ℝ) (K c : ℝ) : ℝ :=
  |diskLog S 0| + π * |stripCeiling S| + π * K * |log (2 * c)|

theorem disk_lower (h : LogEstimate S b K U) {s : ℝ} (hs : 0 < s) (hc : s ≤ 2 * c) (t : ℝ) :
    -(intercept S K c + π * K * |t|) ≤ diskLog S (t + log s) := by
  have hK := mul_nonneg pi_pos.le h.constant
  unfold intercept
  rcases le_total 0 (t + log s) with ht | ht
  · have he := h.rate.loss ht
    have hl := (log_le_log hs hc).trans (le_abs_self _)
    linarith only [he, neg_le_abs (diskLog S 0), mul_nonneg pi_pos.le (abs_nonneg (stripCeiling S)),
      mul_le_mul_of_nonneg_left hl hK, mul_le_mul_of_nonneg_left (le_abs_self t) hK]
  · have hn := average_nonneg h.entropy.nonneg (Metric.ball 0 (exp (t + log s)))
    have hl := (mul_le_mul_of_nonneg_right (le_abs_self (stripCeiling S))
      (exp_pos (t + log s)).le).trans
        (mul_le_of_le_one_right (abs_nonneg _) (exp_le_one_iff.mpr ht))
    change 0 ≤ diskCost S (exp (t + log s)) at hn
    simp only [diskLog, diskRemainder]
    linarith only [hn, abs_nonneg (diskCost S (exp 0) - π * stripCeiling S * exp 0),
      mul_le_mul_of_nonneg_left hl pi_pos.le, mul_nonneg hK (abs_nonneg t),
      mul_nonneg hK (abs_nonneg (log (2*c)))]

theorem Aligned.lower (h : Aligned q S t c) (hs : LogEstimate S b K U) :
    -(intercept S K c + π * K * |t|) + π * ((q.loop.R + q.loop.r) * q.side.force) ≤
      q.potential := by
  rw [h.potential_eq]
  apply add_le_add _ le_rfl
  have h₁ := disk_lower hs q.sector.1 (q.sector.2.trans
    (mul_le_mul_of_nonneg_left h.bound two_pos.le)) t
  have h₂ := disk_lower hs q.radius_pos (by linarith [q.radius_pos, h.bound] : q.loop.r ≤ 2 * c) t
  linarith only [h₁, h₂]

theorem Aligned.work_le (h : Aligned q S t c) (hs : LogEstimate S b K U) (hβ : q.side.β ≤ π / 2) :
    π * q.work ≤ q.potential + (intercept S K c + π * K * |t|) := by
  have hr : q.side.s ≤ q.loop.R + q.loop.r := by rw [q.radius]; exact le_add_of_nonneg_left q.sector.1.le
  have he : q.work ≤ (q.loop.R + q.loop.r) * q.side.force :=
    (q.side.toArcTail.work_le_force hβ).trans
      (mul_le_mul_of_nonneg_right hr q.side.toArcTail.force_nonneg)
  linarith only [h.lower hs, mul_le_mul_of_nonneg_left he pi_pos.le]

/-- Uniform constant for times before lattice scale one. -/
def smallBound (S : Finset Site → ℝ) (b U c : ℝ) : ℝ :=
  U + π * (3 * c * (|stripCeiling S| + 4 * c * b))

theorem Aligned.negative (h : Aligned q S t c) (hs : LogEstimate S b K U) (ht : t ≤ 0)
    (hr : q.side.ray ≤ |stripCeiling S| / 2 * tan (q.side.β / 2))
    (hg : ∀ φ ∈ Icc 0 q.side.β, q.side.gap φ ≤ 2 * b) :
    q.potential ≤ smallBound S b U c := by
  have hn : q.side.N ≤ 1 := by rw [h.same, h.scale]; exact exp_le_one_iff.mpr ht
  have hc := q.radius_pos.trans_le h.bound
  have hb := (abs_nonneg _).trans (hs.entropy.site 0 ∅)
  have hl : q.side.N * q.side.s ≤ c := by
    rw [q.radius]
    exact (mul_le_of_le_one_left q.radius_pos.le hn).trans h.bound
  have hi := q.side.toArcTail.force_le hr hg
  have hm : q.side.force ≤ |stripCeiling S| + 4 * c * b := by
    have hp : 0 ≤ |stripCeiling S| / 2 + 2 * q.side.N * q.side.s * b := by
      have := q.side.N_pos
      have := q.side.s_pos
      positivity
    apply hi.trans
    apply (mul_le_mul (mul_le_of_le_one_left hp hn)
      (show 1 - cos q.side.β ≤ 2 by linarith [neg_one_le_cos q.side.β])
      (sub_nonneg.mpr (cos_le_one _)) hp).trans
    linarith only [mul_le_mul_of_nonneg_right hl hb]
  rw [h.potential_eq, smallBound]
  apply add_le_add (by linarith only [hs.disk (t + log q.loop.R), hs.disk (t + log q.loop.r)])
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul (by linarith [q.sector.2, h.bound]) hm q.side.toArcTail.force_nonneg
      (by positivity)) pi_pos.le

end UniqueCFT.Geometry.SingleWing
end
