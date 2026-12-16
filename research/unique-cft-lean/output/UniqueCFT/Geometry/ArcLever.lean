module

public import UniqueCFT.Geometry.ArcGraph
public import UniqueCFT.Geometry.Repair
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! Uniform control of the rotational arms along every one of the four
small arcs. The angle threshold and constant do not depend on the radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Set Real
open scoped Topology

/-- Angular chart and upper bound for the aperture of a normal. -/
structure NearTop (a : ℝ) (u : Plane) : Prop where
  chart : normal (angle u) = u
  bound : |angle u| ≤ 16 * a

theorem NormalSlope.near_top {u : ℝ → Plane} {v : ℝ}
    (h : NormalSlope u v) (hv : |v| < 16) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), NearTop a (u a) := by
  filter_upwards [h.chart, h.angle_ratio.abs.eventually (gt_mem_nhds hv), self_mem_nhdsWithin]
    with a ha hd (hp : 0 < a)
  refine ⟨ha, ?_⟩
  rw [abs_div, abs_of_pos hp] at hd
  exact ((div_lt_iff₀ hp).mp hd).le

theorem NearTop.intermediate {a : ℝ} {u v : Plane}
    (hu : NearTop a u) (hv : NearTop a v) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |arcAngle u v t| ≤ 16 * a := by
  have hs : arcAngle u v t ∈ uIcc (angle u) (angle v) := by
    rw [mem_uIcc]
    unfold arcAngle
    rcases le_total (angle u) (angle v) with h | h
    · left
      constructor <;> nlinarith [ht.1, ht.2]
    · right
      constructor <;> nlinarith [ht.1, ht.2]
  exact abs_le.mpr (uIcc_subset_Icc (abs_le.mp hu.bound) (abs_le.mp hv.bound) hs)

theorem NearTop.arm_bound {a θ : ℝ} {u : Plane}
    (hu : NearTop a u) (hθ : |θ| ≤ 16 * a) :
    |arm u (normal θ)| ≤ 32 * a := by
  rw [← hu.chart, arm_normal]
  exact abs_sin_le_abs.trans ((abs_sub _ _).trans (by linarith only [hu.bound, hθ]))

/-- Absolute arm bound on the entire closed arc, including its interiors. -/
def ArmBound (p u v : Plane) (s B : ℝ) : Prop :=
  ∀ t ∈ Icc (0 : ℝ) 1, |arm (arcPath p u v s t) (normal (arcAngle u v t))| ≤ B

/-- An arc can be replaced by its center in the force arm. -/
theorem path_arm_center (p u v : Plane) (s t : ℝ) :
    arm (arcPath p u v s t) (normal (arcAngle u v t)) =
      arm (p - s • u) (normal (arcAngle u v t)) := by
  rw [arcPath, circleArc, arcEnd, arm_add, arm_smul, arm_sub, arm_self, arm_sub, arm_smul]
  ring

namespace FourArc

/-- The four arms, uniformly after extracting one factor of the angle
and one factor of R + r. -/
theorem eventually_arm_bound :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r →
      let B := 96 * a * (R + r)
      ArmBound (p₀ R r a) (n₀ a) (n₁ a) r B ∧
      ArmBound (p₁ R r a) (n₁ a) (n₂ a) (-R) B ∧
      ArmBound (p₂ R r a) (n₂ a) (n₃ a) r B ∧
      ArmBound (p₃ R r a) (n₃ a) (n₄ a) (-R) B := by
  filter_upwards [slope₀.near_top (by norm_num), slope₁.near_top (by norm_num),
    slope₂.near_top (by norm_num), slope₃.near_top (by norm_num), slope₄.near_top (by norm_num),
    self_mem_nhdsWithin] with a h₀ h₁ h₂ h₃ h₄ (ha : 0 < a) R r hR hr
  have hd := add_pos hR hr
  have mulBound {z : ℝ} (hz : |z| ≤ 96 * a) : |(R + r) * z| ≤ 96 * a * (R + r) := by
    rw [abs_mul, abs_of_pos hd, mul_comm]
    exact mul_le_mul_of_nonneg_right hz hd.le
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t ht
    have he : p₀ R r a - r • n₀ a = (R + r) • n₀ a := by
      ext <;> simp [p₀] <;> ring
    rw [path_arm_center, he, arm_smul]
    exact mulBound ((h₀.arm_bound (h₀.intermediate h₁ ht)).trans (by linarith only [ha]))
  · intro t ht
    have he : p₁ R r a - (-R) • n₁ a = (R + r) • (n₀ a + n₁ a) := by
      rw [first_joint]
      ext <;> simp <;> ring
    rw [path_arm_center, he, arm_smul, arm_add]
    have hθ := h₁.intermediate h₂ ht
    exact mulBound ((abs_add_le _ _).trans (by
      linarith only [ha, h₀.arm_bound hθ, h₁.arm_bound hθ]))
  · intro t ht
    have he : p₂ R r a - r • n₂ a = (R + r) • (n₀ a + n₁ a - n₂ a) := by
      rw [second_joint]
      ext <;> simp <;> ring
    rw [path_arm_center, he, arm_smul, arm_sub, arm_add]
    have hθ := h₂.intermediate h₃ ht
    apply mulBound
    exact (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans (by
      linarith only [h₀.arm_bound hθ, h₁.arm_bound hθ, h₂.arm_bound hθ]))
  · intro t ht
    have he : p₃ R r a - (-R) • n₃ a = (R + r) • ((2 : ℝ) • n₄ a) := by
      rw [third_joint, smul_smul, mul_comm (R + r) 2, neg_smul, sub_neg_eq_add, sub_add_cancel]
    rw [path_arm_center, he, arm_smul, arm_smul]
    have hθ := h₃.intermediate h₄ ht
    apply mulBound
    rw [abs_mul, abs_of_pos two_pos]
    linarith only [ha, h₄.arm_bound hθ]

end FourArc
end UniqueCFT.Geometry
end
