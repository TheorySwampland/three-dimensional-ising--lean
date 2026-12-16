module

public import UniqueCFT.Entropy.SweepDisk

/-! A single concentric separation test for opposite quarter sweeps
of arbitrary radii in the loop sector. The center orbit has radius
d = R+r and the swept disks have radius at most 2d/3. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Real Metric Set

/-- The two opposite quarter sweeps correspond to signs 1 and −1. -/
def loopQuarter (R r s : ℝ) : Set ℂ :=
  swept r (quarter ((R + r) / 2) s s)

theorem window_loopQuarter (R r s : ℝ) : Window (loopQuarter R r s) :=
  window_swept _ (isBounded_sphere.subset (quarter_subset _ _ _))

namespace LoopQuarter

/-- A common center on the diagonal through the positive quarter. -/
def center (d : ℝ) : ℂ := Complex.mk (3 * d) (3 * d)

private theorem dist_sq (d : ℝ) (z : ℂ) :
    dist z (center d) ^ 2 = ‖z‖ ^ 2 + 18 * d ^ 2 - 6 * d * (z.re + z.im) := by
  rw [dist_eq_norm, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  simp only [center]
  ring

variable {d R r : ℝ} {z : ℂ}

theorem positive (hd : 0 < d) (hz : z ∈ quarter (d/2) 1 1) :
    dist z (center d) ≤ 29 / 8 * d := by
  obtain ⟨hn, hx, hy⟩ := hz
  rw [show 2 * (d / 2) = d by ring] at hn
  rw [one_mul] at hx hy
  have he : d ≤ z.re + z.im := by
    rw [← sq_le_sq₀ hd.le (add_nonneg hx hy), ← hn, Complex.sq_norm, Complex.normSq_apply]
    linarith only [mul_nonneg hx hy]
  rw [← sq_le_sq₀ dist_nonneg (by positivity : (0 : ℝ) ≤ 29 / 8 * d), dist_sq, hn]
  linarith only [mul_le_mul_of_nonneg_left he hd.le, sq_nonneg d]

theorem negative (hd : 0 < d) (hz : z ∈ quarter (d/2) (-1) (-1)) :
    5 * d ≤ dist z (center d) := by
  obtain ⟨hn, hx, hy⟩ := hz
  rw [show 2 * (d / 2) = d by ring] at hn
  rw [neg_one_mul] at hx hy
  have he : d ≤ -z.re + -z.im := by
    rw [← sq_le_sq₀ hd.le (add_nonneg hx hy), ← hn, Complex.sq_norm, Complex.normSq_apply]
    linarith only [mul_nonneg hx hy]
  rw [← sq_le_sq₀ (by positivity : (0 : ℝ) ≤ 5 * d) dist_nonneg, dist_sq, hn]
  linarith only [mul_le_mul_of_nonneg_left he hd.le]

/-- The first quarter fits in the inner ball. -/
theorem inside (hd : 0 < R + r) (hr : r ≤ 2 * R) :
    loopQuarter R r 1 ⊆ ball (center (R+r)) (43/10 * (R+r)) := by
  intro p hp
  obtain ⟨z, hz, h⟩ := mem_swept.mp hp
  rw [mem_ball]
  linarith only [dist_triangle p z (center (R+r)), positive hd hz, h, hd, hr]

/-- The opposite quarter is outside a ball with an extra buffer. -/
theorem outside (hd : 0 < R + r) (hr : r ≤ 2 * R) :
    Disjoint (loopQuarter R r (-1)) (ball (center (R+r)) (43/10 * (R+r) + (R+r)/40)) := by
  apply Set.disjoint_left.mpr
  intro p hp hp'
  obtain ⟨z, hz, h⟩ := mem_swept.mp hp
  rw [mem_ball] at hp'
  rw [dist_comm p z] at h
  linarith only [dist_triangle z p (center (R+r)), negative hd hz, h, hd, hr, hp']

/-- Separation of the two actual windows via one disk exterior with
a fixed radius-to-gap ratio of 172. -/
theorem mutual_le {S : Finset Site → ℝ} (he : ExteriorMonotone S)
    (hs : TranslationInvariant S) (hd : 0 < R + r) (hr : r ≤ 2 * R) :
    mutualCost S (loopQuarter R r 1) (loopQuarter R r (-1)) ≤
      exteriorCost S (ball 0 (43/10 * (R+r))) (ball 0 (43/10 * (R+r) + (R+r)/40)) := by
  rw [← exteriorCost_ball_translate hs (center (R+r))]
  exact mutualCost_le_exteriorCost he (window_loopQuarter _ _ _) (window_loopQuarter _ _ _)
    (window_ball _ _) (window_ball _ _) (inside hd hr) (ball_subset_ball (by linarith))
    (outside hd hr)

end LoopQuarter
end UniqueCFT.Entropy.Sweep
end
