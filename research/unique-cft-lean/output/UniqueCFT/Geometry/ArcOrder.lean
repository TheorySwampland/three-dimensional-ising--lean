module

public import UniqueCFT.Geometry.ArcClear

/-! The order of normals needed for comparisons with the part of the
base circle outside the horizontal span of the patch. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Set Real
open scoped Topology

theorem Up.bounded {u : Plane} (hu : Up u) : |u.1| ≤ 1 ∧ u.2 ≤ 1 := by
  have h := hu.unit
  unfold square dot at h
  exact ⟨abs_le.mpr ⟨by nlinarith [sq_nonneg u.2], by nlinarith [sq_nonneg u.2]⟩,
    by nlinarith [sq_nonneg u.1]⟩

theorem NearTop.narrow {u : Plane} {a : ℝ} (h : NearTop a u) (ha : 16 * a ≤ 1 / 4) :
    |u.1| ≤ 1 / 4 := by
  have hx : |(normal (angle u)).1| ≤ 1 / 4 := abs_sin_le_abs.trans (h.bound.trans ha)
  rwa [h.chart] at hx

namespace FourArc

variable {a : ℝ}

theorem Tiny.up₀ (h : Tiny a) : Up (n₀ a) := Up.of_near h.zero h.small
theorem Tiny.up₁ (h : Tiny a) : Up (n₁ a) := Up.of_near h.first h.small
theorem Tiny.up₂ (h : Tiny a) : Up (n₂ a) := Up.of_near h.second h.small
theorem Tiny.up₃ (h : Tiny a) : Up (n₃ a) := Up.of_near h.third h.small
theorem Tiny.up₄ (h : Tiny a) : Up (n₄ a) := Up.of_near h.last h.small

theorem Tiny.sine {u v : Plane} (hu : NearTop a u) (hv : NearTop a v)
    (he : angle u < angle v) : u.1 < v.1 := by
  have hh := strictMonoOn_sin (arcsin_mem_Icc u.1) (arcsin_mem_Icc v.1) he
  change (normal (angle u)).1 < (normal (angle v)).1 at hh
  rwa [hu.chart, hv.chart] at hh

theorem Tiny.mixed (h : Tiny a) :
    (n₂ a).1 < (n₁ a).1 ∧ (n₂ a).1 < (n₃ a).1 ∧ (n₄ a).1 < (n₃ a).1 :=
  ⟨Tiny.sine h.second h.first (by linarith [h.two, h.pos]),
   Tiny.sine h.second h.third (by linarith [h.three, h.pos]),
   Tiny.sine h.last h.third (by linarith [h.four, h.pos])⟩

/-- This extra ordering is needed only for the two non-tangent
comparisons with the retained base circle. -/
structure Ordered (a : ℝ) : Prop extends Tiny a where
  inside : |(n₂ a).1| ≤ (n₁ a).1
  early : (n₁ a).1 ≤ (n₄ a).1
  negative : (n₂ a).1 < 0

theorem eventually_ordered : ∀ᶠ a in 𝓝[>] (0 : ℝ), Ordered a := by
  filter_upwards [eventually_tiny, self_mem_nhdsWithin,
    slope₁.horizontal.eventually (lt_mem_nhds (by norm_num : (2 : ℝ) < 8)),
    slope₁.horizontal.eventually (gt_mem_nhds (by norm_num : (8 : ℝ) < 10)),
    slope₂.horizontal.eventually (lt_mem_nhds (by norm_num : (-2 : ℝ) < -1)),
    slope₂.horizontal.eventually (gt_mem_nhds (by norm_num : (-1 : ℝ) < 0)),
    slope₄.horizontal.eventually (lt_mem_nhds (by norm_num : (10 : ℝ) < 12))]
    with a h (ha : 0 < a) h₁ h₂ h₃ h₄ h₅
  have hx := (lt_div_iff₀ ha).mp h₁
  have hy := (div_lt_iff₀ ha).mp h₂
  have hz := (lt_div_iff₀ ha).mp h₃
  have hw := (div_lt_iff₀ ha).mp h₄
  have hu := (lt_div_iff₀ ha).mp h₅
  exact ⟨h, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem Ordered.first_pos (h : Ordered a) : 0 < (n₁ a).1 :=
  (abs_pos.mpr h.negative.ne).trans_le h.inside

theorem Ordered.last_pos (h : Ordered a) : 0 < (n₄ a).1 := h.first_pos.trans_le h.early

theorem Ordered.height (h : Ordered a) : (n₁ a).2 ≤ (n₂ a).2 :=
  h.up₂.vertical h.up₁ (h.inside.trans (le_abs_self _))

theorem Ordered.exit (h : Ordered a) : (n₃ a).2 ≤ (n₄ a).2 :=
  h.up₄.vertical h.up₃ (by rw [abs_of_pos h.last_pos]; exact h.mixed.2.2.le.trans (le_abs_self _))

end FourArc
end UniqueCFT.Geometry
end
