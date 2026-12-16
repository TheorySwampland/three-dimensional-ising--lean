module

public import UniqueCFT.Entropy.Loop.Quadrant

/-! Two opposite three-quarter sweeps cover exactly the annulus. Their
overlap consists of the two short sweeps for the entire radius sector
of the loop calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Real Set Geometry Metric

/-- The orbit radius d is R+r. The condition 3r ≤ 2d is r ≤ 2R. -/
structure Gap (d r : ℝ) : Prop where
  pos : 0 < r
  margin : 3 * r ≤ 2 * d

variable {d r : ℝ}

theorem Gap.large (h : Gap d r) : 0 < d := by linarith [h.pos, h.margin]

theorem Gap.spaced (h : Gap d r) : (2 * r) ^ 2 < 2 * d ^ 2 := by
  linarith only [sq_pos_of_pos h.pos, pow_le_pow_left₀
    (show 0 ≤ 3 * r by linarith [h.pos]) h.margin 2]

theorem Gap.sphere (h : Gap d r) :
    swept r (sphere 0 d) = ball 0 (d + r) \ closedBall 0 (d - r) := by
  ext z
  rw [Set.mem_sdiff, mem_ball, mem_closedBall, dist_zero_right, not_le]
  constructor
  · intro hz
    obtain ⟨x, hx, ht⟩ := mem_swept.mp hz
    rw [mem_sphere] at hx
    have h₁ := dist_triangle z x 0
    have h₂ := dist_triangle_left x 0 z
    simp only [dist_zero_right] at h₁ h₂ hx
    constructor <;> linarith
  · rintro ⟨hz, hz'⟩
    refine mem_swept.mpr ⟨(d : ℂ) * direction z, ?_, ?_⟩
    · rw [mem_sphere, dist_zero_right, norm_mul, Circle.norm_coe, mul_one,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos h.large]
    · rw [dist_eq_norm, show z - (d : ℂ) * direction z =
          ((‖z‖ - d : ℝ) : ℂ) * direction z by
            rw [Complex.ofReal_sub, sub_mul, norm_mul_direction],
        norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith

theorem Gap.opposite (h : Gap d r) :
    Disjoint (swept r (quarter (d/2) (-1) 1)) (swept r (quarter (d/2) 1 (-1))) := by
  apply Set.disjoint_left.mpr
  intro p hp hq
  obtain ⟨z, ⟨hz, hz₁, hz₂⟩, h₁⟩ := mem_swept.mp hp
  obtain ⟨w, ⟨hw, hw₁, hw₂⟩, h₂⟩ := mem_swept.mp hq
  have ht : dist z w < 2 * r := by linarith [dist_triangle_left z w p, dist_comm p z]
  have hs := (sq_lt_sq₀ dist_nonneg (mul_pos two_pos h.pos).le).mpr ht
  rw [dist_eq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hs
  have he := congrArg (· ^ 2) hz
  have he' := congrArg (· ^ 2) hw
  rw [Complex.sq_norm, Complex.normSq_apply] at he he'
  linarith only [hs, he, he', h.spaced, mul_nonneg hz₁ hw₁, mul_nonneg hz₂ hw₂]

def long₁ (d r : ℝ) := region d r 0 (12 * angleWidth)
def long₂ (d r : ℝ) := region d r (8 * angleWidth) (20 * angleWidth)

theorem long₁_eq (hd : 0 < d) (r : ℝ) : long₁ d r = swept r (arc (d/2) 1) := by
  have hp := angleWidth_pos
  unfold long₁
  rw [← join d r (b := 8 * angleWidth) (by linarith) (by linarith),
    ← join d r (b := 4 * angleWidth) (by linarith) (by linarith)]
  simp only [region, path₀ hd, path₁ hd, path₂ hd, arc, swept_union]

theorem long₂_eq (hd : 0 < d) (r : ℝ) : long₂ d r = swept r (arc (d/2) (-1)) := by
  have hp := angleWidth_pos
  unfold long₂
  rw [← join d r (b := 16 * angleWidth) (by linarith) (by linarith),
    ← join d r (b := 12 * angleWidth) (by linarith) (by linarith)]
  simp only [region, path₂ hd, path₃ hd, path₄ hd, arc, neg_neg, swept_union]

theorem Gap.cover (h : Gap d r) :
    long₁ d r ∪ long₂ d r = ball 0 (d + r) \ closedBall 0 (d - r) := by
  rw [long₁_eq h.large, long₂_eq h.large, ← swept_union, arc_union,
    show 2 * (d / 2) = d by ring, h.sphere]

theorem Gap.overlap (h : Gap d r) :
    long₁ d r ∩ long₂ d r =
      swept r (quarter (d/2) 1 1) ∪ swept r (quarter (d/2) (-1) (-1)) := by
  rw [long₁_eq h.large, long₂_eq h.large]
  ext p
  have hx : p ∈ swept r (quarter (d/2) (-1) 1) → p ∉ swept r (quarter (d/2) 1 (-1)) :=
    fun hp => Set.disjoint_left.mp h.opposite hp
  simp only [arc, neg_neg, swept_union, mem_union, mem_inter_iff]
  tauto

end UniqueCFT.Entropy.Sweep.ArcLoop
end
