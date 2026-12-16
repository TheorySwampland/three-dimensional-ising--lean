module

public import UniqueCFT.Geometry.ArcGraph

/-! The four short arcs form one compact graph above the horizontal axis,
meeting the retained part of the original circle exactly at the two cut
points. The angular threshold works simultaneously for all positive radii. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry

open Filter Set Real
open scoped Topology

/-- The part of the original circle remaining after the open interval of
horizontal coordinates between the cut points is deleted from the upper half. -/
def retainedCircle (s : ℝ) (p q : Plane) : Set Plane :=
  {z | square z = s ^ 2 ∧ (z.1 ≤ p.1 ∨ q.1 ≤ z.1 ∨ z.2 ≤ 0)}

theorem GraphSpan.inter_retained {s : Set Plane} {p q : Plane} {r : ℝ}
    (h : GraphSpan s p q) (hp : square p = r ^ 2) (hq : square q = r ^ 2)
    (hu : ∀ z ∈ s, 0 < z.2) :
    s ∩ retainedCircle r p q = {p, q} := by
  ext z
  constructor
  · rintro ⟨hz, _, hleft | hright | hlow⟩
    · exact Or.inl (h.eq_start hz hleft)
    · exact Or.inr (h.eq_finish hz hright)
    · exact ((hu z hz).not_ge hlow).elim
  · rintro (rfl | hq')
    · exact ⟨h.start, hp, Or.inl le_rfl⟩
    · obtain rfl : z = q := hq'
      exact ⟨h.finish, hq, Or.inr (Or.inl le_rfl)⟩

theorem square_smul (s : ℝ) (u : Plane) : square (s • u) = s ^ 2 * square u := by
  simp [square, dot]
  ring

namespace FourArc

/-- The alternating signed arcs replacing the removed part of the circle. -/
def chain (R r a : ℝ) : Set Plane :=
  arcSection (p₀ R r a) (n₀ a) (n₁ a) r ∪
  arcSection (p₁ R r a) (n₁ a) (n₂ a) (-R) ∪
  arcSection (p₂ R r a) (n₂ a) (n₃ a) r ∪
  arcSection (p₃ R r a) (n₃ a) (n₄ a) (-R)

/-- All four signed angles move to the right at small aperture. -/
theorem eventually_graph :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r →
      GraphSpan (chain R r a) (p₀ R r a) (p₄ R r a) := by
  filter_upwards [eventually_turns, slope₀.chart, slope₁.chart, slope₂.chart, slope₃.chart,
    slope₄.chart, self_mem_nhdsWithin] with a h h₀ h₁ h₂ h₃ h₄ (ha : 0 < a) R r hR hr
  obtain ⟨h1, h2, h3, h4⟩ := h
  have q₀ := arcSection_graph (p := p₀ R r a) h₀ h₁ (mul_pos hr (by linarith))
  have q₁ := arcSection_graph (p := p₁ R r a) h₁ h₂
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith))
  have q₂ := arcSection_graph (p := p₂ R r a) h₂ h₃ (mul_pos hr (by linarith))
  have q₃ := arcSection_graph (p := p₃ R r a) h₃ h₄
    (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hR) (by linarith))
  exact ((q₀.join q₁).join q₂).join q₃

private theorem height_range {p u v z : Plane} {s : ℝ} (hz : z ∈ arcSection p u v s) :
    ∃ c : ℝ, 0 ≤ c ∧ c ≤ 1 ∧ z.2 = p.2 + s * (c - u.2) := by
  obtain ⟨t, ht, rfl⟩ := hz
  exact ⟨_, cos_nonneg_of_mem_Icc (arcAngle_mem u v ht), cos_le_one _, rfl⟩

/-- Uniform separation from the retained lower semicircle. -/
theorem eventually_upper :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r →
      ∀ z ∈ chain R r a, 0 < z.2 := by
  filter_upwards [slope₁.vertical.eventually (lt_mem_nhds zero_lt_one),
    slope₄.vertical.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) / 2 < 1))]
    with a h₁ h₄ R r hR hr z hz
  have hd := add_pos hR hr
  have h₀ : (n₀ a).2 = 1 := by simp [n₀]
  have h₂ : (n₂ a).2 ≤ 1 := cos_le_one _
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨c, hc, _, he⟩ := height_range hz
    rw [he, p₀, Prod.smul_snd, smul_eq_mul, h₀]
    nlinarith [mul_nonneg hr.le hc]
  · obtain ⟨c, _, hc, he⟩ := height_range hz
    rw [he, first_joint]
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, h₀]
    nlinarith only [hr, mul_pos hd h₁, mul_le_mul_of_nonneg_left hc hR.le]
  · obtain ⟨c, hc, _, he⟩ := height_range hz
    rw [he, second_joint]
    simp only [Prod.snd_add, Prod.snd_sub, Prod.smul_snd, smul_eq_mul, h₀]
    nlinarith only [mul_pos hd h₁, mul_nonneg hr.le hc, mul_le_mul_of_nonneg_left h₂ hd.le]
  · obtain ⟨c, _, hc, he⟩ := height_range hz
    rw [he, third_joint]
    simp only [Prod.snd_sub, Prod.smul_snd, smul_eq_mul]
    nlinarith only [hr, mul_lt_mul_of_pos_left h₄ hd, mul_le_mul_of_nonneg_left hc hR.le]

/-- The four arcs cannot self-intersect or cross the part of the
base circle that has been retained. -/
theorem eventually_simple :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ R r : ℝ, 0 < R → 0 < r →
      GraphSpan (chain R r a) (p₀ R r a) (p₄ R r a) ∧
      chain R r a ∩ retainedCircle (R + 2 * r) (p₀ R r a) (p₄ R r a) =
        {p₀ R r a, p₄ R r a} := by
  filter_upwards [eventually_graph, eventually_upper] with a hg hu R r hR hr
  have h := hg R r hR hr
  refine ⟨h, h.inter_retained ?_ ?_ (hu R r hR hr)⟩
  · rw [p₀, square_smul, n₀, square_normal, mul_one]
  · rw [closure, square_smul, n₄, square_normal, mul_one]

end FourArc
end UniqueCFT.Geometry
end
