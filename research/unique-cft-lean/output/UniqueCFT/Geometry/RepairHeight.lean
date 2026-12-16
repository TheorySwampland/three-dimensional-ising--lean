module

public import UniqueCFT.Geometry.Repair

/-! The normal projection of each interior joint is r + (R + r) hᵢ.
All coefficients hᵢ are independent of both radii and tend to one.
Consequently the same radius test, multiplied by R + r, can be used for
every error term in the torque identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter
open scoped Topology

theorem dot_smul (s : ℝ) (p u : Plane) : dot (s • p) u = s * dot p u := by
  simp [dot]
  ring

theorem dot_add (p q u : Plane) : dot (p + q) u = dot p u + dot q u := by
  simp [dot]
  ring

theorem dot_sub (p q u : Plane) : dot (p - q) u = dot p u - dot q u := by
  simp [dot]
  ring

theorem NormalSlope.dot_limit {u w : ℝ → Plane} {v t : ℝ}
    (hu : NormalSlope u v) (hw : NormalSlope w t) :
    Tendsto (fun a => dot (u a) (w a)) (𝓝[>] 0) (𝓝 1) := by
  simpa [dot] using (hu.fst.mul hw.fst).add (hu.vertical.mul hw.vertical)

namespace FourArc

/-- Interior normal projections after subtracting r and dividing by R + r. -/
def height₁ (a : ℝ) : ℝ := dot (n₀ a) (n₁ a)

def height₂ (a : ℝ) : ℝ := dot (n₀ a + n₁ a) (n₂ a) - 1

def height₃ (a : ℝ) : ℝ := 2 * dot (n₄ a) (n₃ a) - 1

theorem height₁_limit : Tendsto height₁ (𝓝[>] 0) (𝓝 1) := slope₀.dot_limit slope₁

theorem height₂_limit : Tendsto height₂ (𝓝[>] 0) (𝓝 1) := by
  have h := ((slope₀.dot_limit slope₂).add (slope₁.dot_limit slope₂)).sub_const 1
  unfold height₂
  simpa only [dot_add, add_sub_cancel_right] using h

theorem height₃_limit : Tendsto height₃ (𝓝[>] 0) (𝓝 1) := by
  have h := ((slope₄.dot_limit slope₃).const_mul 2).sub_const 1
  rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num] at h
  exact h

theorem initial_height (R r a : ℝ) : dot (p₀ R r a) (n₀ a) = R + 2 * r := by
  rw [p₀, dot_smul, show dot (n₀ a) (n₀ a) = 1 from square_normal 0, mul_one]

theorem terminal_height (R r a : ℝ) : dot (p₄ R r a) (n₄ a) = R + 2 * r := by
  rw [closure, dot_smul, show dot (n₄ a) (n₄ a) = 1 from square_normal _, mul_one]

theorem first_height (R r a : ℝ) (hu : square (n₁ a) = 1) :
    dot (p₁ R r a) (n₁ a) = r + (R + r) * height₁ a := by
  rw [first_joint, dot_add, dot_smul, dot_smul, show dot (n₁ a) (n₁ a) = 1 from hu, height₁]
  ring

theorem second_height (R r a : ℝ) :
    dot (p₂ R r a) (n₂ a) = r + (R + r) * height₂ a := by
  rw [second_joint, dot_sub, dot_smul, dot_smul, show dot (n₂ a) (n₂ a) = 1 from square_normal _,
    height₂]
  ring

theorem third_height (R r a : ℝ) (hu : square (n₃ a) = 1) :
    dot (p₃ R r a) (n₃ a) = r + (R + r) * height₃ a := by
  rw [third_joint, dot_sub, dot_smul, dot_smul, show dot (n₃ a) (n₃ a) = 1 from hu, height₃]
  ring

end FourArc
end UniqueCFT.Geometry
end
