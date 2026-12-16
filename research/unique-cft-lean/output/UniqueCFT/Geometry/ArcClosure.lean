module

public import UniqueCFT.Geometry.ArcNormal

/-! The signed circles of radii r, −R, r, −R replace a segment of the
circle of radius R + 2r. All endpoint identities are exact. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Real
open scoped Topology

/-- Endpoint of a signed circle with initial position p, initial normal u,
terminal normal v and signed radius s. -/
def arcEnd (p u v : Plane) (s : ℝ) : Plane := p + s • (v - u)

/-- A signed circle starting with position p and normal u. -/
def circleArc (p u : Plane) (s θ : ℝ) : Plane := arcEnd p u (normal θ) s

theorem circleArc_start (p : Plane) (s θ : ℝ) : circleArc p (normal θ) s θ = p := by
  simp [circleArc, arcEnd]

/-- The velocity with respect to angle is the signed radius times
the common tangent direction. -/
theorem circleArc_deriv (p u : Plane) (s θ : ℝ) :
    HasDerivAt (circleArc p u s) (s • tangent (normal θ)) θ := by
  have h := ((Real.hasDerivAt_sin θ).prodMk (Real.hasDerivAt_cos θ))
  have hn : HasDerivAt normal (tangent (normal θ)) θ := h
  exact ((hn.sub_const u).const_smul s).const_add p

/-- On arcs facing the upper half-plane, increasing angle at positive
radius and decreasing angle at negative radius both move to the right. -/
theorem circleArc_increases {p u : Plane} {s θ φ : ℝ}
    (hθ : θ ∈ Set.Icc (-(π / 2)) (π / 2)) (hφ : φ ∈ Set.Icc (-(π / 2)) (π / 2))
    (hd : 0 < s * (φ - θ)) :
    (circleArc p u s θ).1 < (circleArc p u s φ).1 := by
  simp only [circleArc, arcEnd, normal, Prod.fst_add, Prod.smul_fst, Prod.fst_sub, smul_eq_mul]
  apply add_lt_add_right
  rcases mul_pos_iff.mp hd with ⟨hs, h⟩ | ⟨hs, h⟩
  · exact mul_lt_mul_of_pos_left
      (sub_lt_sub_right (strictMonoOn_sin hθ hφ (sub_pos.mp h)) _) hs
  · exact mul_lt_mul_of_neg_left
      (sub_lt_sub_right (strictMonoOn_sin hφ hθ (sub_neg.mp h)) _) hs

namespace FourArc

/-- Initial joint on the base circle. -/
def p₀ (R r a : ℝ) : Plane := (R + 2 * r) • n₀ a

/-- First joint at a change of sign of the curvature. -/
def p₁ (R r a : ℝ) : Plane := arcEnd (p₀ R r a) (n₀ a) (n₁ a) r

/-- Second joint at a change of sign of the curvature. -/
def p₂ (R r a : ℝ) : Plane := arcEnd (p₁ R r a) (n₁ a) (n₂ a) (-R)

/-- Third joint at a change of sign of the curvature. -/
def p₃ (R r a : ℝ) : Plane := arcEnd (p₂ R r a) (n₂ a) (n₃ a) r

/-- Joint at the return to the base circle. -/
def p₄ (R r a : ℝ) : Plane := arcEnd (p₃ R r a) (n₃ a) (n₄ a) (-R)

theorem first_joint (R r a : ℝ) :
    p₁ R r a = (R + r) • n₀ a + r • n₁ a := by
  ext <;> simp [p₁, p₀, arcEnd] <;> ring

theorem second_joint (R r a : ℝ) :
    p₂ R r a = (R + r) • (n₀ a + n₁ a) - R • n₂ a := by
  rw [p₂, first_joint]
  ext <;> simp [arcEnd] <;> ring

theorem third_joint (R r a : ℝ) :
    p₃ R r a = (2 * (R + r)) • n₄ a - R • n₃ a := by
  rw [p₃, second_joint, show 2 * (R + r) = (R + r) * 2 by ring,
    ← smul_smul, ← normal_balance]
  ext <;> simp [arcEnd] <;> ring

/-- Exact displacement of the four-arc repair. The endpoint is on the
original circle with the prescribed normal, for every pair of radii. -/
theorem closure (R r a : ℝ) : p₄ R r a = (R + 2 * r) • n₄ a := by
  rw [p₄, third_joint]
  ext <;> simp [arcEnd] <;> ring

/-- For all sufficiently small positive a the four signed angle lengths
are bounded away from zero on the a scale. -/
theorem eventually_turns :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      7 * a < angle (n₁ a) - angle (n₀ a) ∧
      8 * a < angle (n₁ a) - angle (n₂ a) ∧
      15 * a < angle (n₃ a) - angle (n₂ a) ∧
      2 * a < angle (n₃ a) - angle (n₄ a) := by
  have h (u w : ℝ → Plane) {v t c : ℝ} (hu : NormalSlope u v) (hw : NormalSlope w t)
      (hlt : c < v - t) :
      ∀ᶠ a in 𝓝[>] (0 : ℝ), c * a < angle (u a) - angle (w a) := by
    filter_upwards [(hu.angle_ratio.sub hw.angle_ratio).eventually (lt_mem_nhds hlt),
        self_mem_nhdsWithin] with a ha (hp : 0 < a)
    exact (lt_div_iff₀ hp).mp (by rw [sub_div]; exact ha)
  exact (h _ _ slope₁ slope₀ (by norm_num)).and
    ((h _ _ slope₁ slope₂ (by norm_num)).and
      ((h _ _ slope₃ slope₂ (by norm_num)).and (h _ _ slope₃ slope₄ (by norm_num))))

/-- All four signed radii have the orientation required to join the
original circle in increasing horizontal order. -/
theorem eventually_increasing {R r : ℝ} (hR : 0 < R) (hr : 0 < r) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (p₀ R r a).1 < (p₁ R r a).1 ∧ (p₁ R r a).1 < (p₂ R r a).1 ∧
      (p₂ R r a).1 < (p₃ R r a).1 ∧ (p₃ R r a).1 < (p₄ R r a).1 := by
  have hj (p u v : Plane) (s : ℝ) (hu : normal (angle u) = u) (hv : normal (angle v) = v)
      (hd : 0 < s * (angle v - angle u)) : p.1 < (arcEnd p u v s).1 := by
    have hp := circleArc_increases (p := p) (u := u) (θ := angle u) (φ := angle v)
      (arcsin_mem_Icc u.1) (arcsin_mem_Icc v.1) hd
    simpa only [circleArc, arcEnd, hu, hv, sub_self, smul_zero, add_zero] using hp
  filter_upwards [eventually_turns, slope₀.chart, slope₁.chart, slope₂.chart,
    slope₃.chart, slope₄.chart, self_mem_nhdsWithin] with a h h₀ h₁ h₂ h₃ h₄ (ha : 0 < a)
  obtain ⟨h1, h2, h3, h4⟩ := h
  exact ⟨hj _ _ _ r h₀ h₁ (mul_pos hr (by linarith)),
    hj _ _ _ (-R) h₁ h₂ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith)),
    hj _ _ _ r h₂ h₃ (mul_pos hr (by linarith)),
    hj _ _ _ (-R) h₃ h₄ (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith))⟩

end FourArc
end UniqueCFT.Geometry
end
