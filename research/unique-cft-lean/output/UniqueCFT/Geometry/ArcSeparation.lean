module

public import UniqueCFT.Geometry.ArcCenter
public import UniqueCFT.Geometry.ArcTangent

/-! None of the four open support disks meets the replacement chain.
The only nontrivial same-sign comparisons use the shared chord. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

open Set

structure Outside (R r a : ℝ) (z : Plane) : Prop where
  first : r ^ 2 ≤ square (z - c₀ R r a)
  second : R ^ 2 ≤ square (z - c₁ R r a)
  third : r ^ 2 ≤ square (z - c₂ R r a)
  fourth : R ^ 2 ≤ square (z - c₃ R r a)

variable {g : CapGraph} {R r a : ℝ} {z n : Plane}

private theorem flip_sep {c d : Plane}
    (hs : (R+r)^2 ≤ square (c-d)) : (r+R)^2 ≤ square (d-c) := by
  rw [add_comm r R, square_sub_comm]
  exact hs

theorem Patch.safe₀ (h : Patch g R r a) (hn : Up n) (h₁ : n.1 ≤ (n₁ a).1) :
    Outside R r a (c₀ R r a + r • n) := by
  have he := radial_distance (c₀ R r a) hn.unit r
  refine ⟨he.ge, separated h.inner.le h.outer.le (flip_sep (h.tiny.sep₁ R r)) he, ?_,
    separated h.inner.le h.outer.le (flip_sep (h.tiny.sep₄ R r)) he⟩
  rw [add_comm (c₀ R r a), add_sub_assoc, ← neg_sub (c₂ R r a), ← sub_eq_add_neg, chord_pos]
  exact chord_clear h.inner.le (le_add_of_nonneg_left h.outer.le) hn.unit
    h.tiny.up₁.unit h.tiny.up₂.unit
    (h.tiny.up₁.chord_dot h.tiny.up₂ hn (Or.inl ⟨h.tiny.mixed.1.le, h₁⟩))

theorem Patch.safe₂ (h : Patch g R r a) (hn : Up n) (h₂ : (n₂ a).1 ≤ n.1) :
    Outside R r a (c₂ R r a + r • n) := by
  have he := radial_distance (c₂ R r a) hn.unit r
  refine ⟨?_, separated h.inner.le h.outer.le (flip_sep (h.tiny.sep₂ R r)) he, he.ge,
    separated h.inner.le h.outer.le (flip_sep (h.tiny.sep₃ R r)) he⟩
  rw [add_comm (c₂ R r a), add_sub_assoc, chord_pos, ← neg_sub (n₂ a), smul_neg, ← sub_eq_add_neg]
  exact chord_clear h.inner.le (le_add_of_nonneg_left h.outer.le) hn.unit
    h.tiny.up₂.unit h.tiny.up₁.unit
    (h.tiny.up₂.chord_dot h.tiny.up₁ hn (Or.inr ⟨h.tiny.mixed.1.le, h₂⟩))

theorem Patch.safe₁ (h : Patch g R r a) (hn : Up n) (h₂ : (n₂ a).1 ≤ n.1) :
    Outside R r a (c₁ R r a - R • n) := by
  have he : square (c₁ R r a - R • n - c₁ R r a) = R ^ 2 := by
    rw [sub_right_comm, sub_self, zero_sub, square_neg, square_smul, hn.unit, mul_one]
  refine ⟨separated h.outer.le h.inner.le (h.tiny.sep₁ R r) he, he.ge,
    separated h.outer.le h.inner.le (h.tiny.sep₂ R r) he, ?_⟩
  have hd : c₃ R r a - (c₁ R r a - R • n) = R • n - (R+r) • (n₂ a - n₃ a) := by
    rw [← neg_sub (n₃ a) (n₂ a), smul_neg, ← chord_neg]
    abel
  rw [square_sub_comm _ (c₃ R r a), hd]
  exact chord_clear h.outer.le (le_add_of_nonneg_right h.inner.le) hn.unit
    h.tiny.up₂.unit h.tiny.up₃.unit
    (h.tiny.up₂.chord_dot h.tiny.up₃ hn (Or.inr ⟨h.tiny.mixed.2.1.le, h₂⟩))

theorem Patch.safe₃ (h : Patch g R r a) (hn : Up n) (h₃ : n.1 ≤ (n₃ a).1) :
    Outside R r a (c₃ R r a - R • n) := by
  have he : square (c₃ R r a - R • n - c₃ R r a) = R ^ 2 := by
    rw [sub_right_comm, sub_self, zero_sub, square_neg, square_smul, hn.unit, mul_one]
  refine ⟨separated h.outer.le h.inner.le (h.tiny.sep₄ R r) he, ?_,
    separated h.outer.le h.inner.le (h.tiny.sep₃ R r) he, he.ge⟩
  have hd : c₁ R r a - (c₃ R r a - R • n) = R • n - (R+r) • (n₃ a - n₂ a) := by
    rw [← chord_neg]
    abel
  rw [square_sub_comm _ (c₁ R r a), hd]
  exact chord_clear h.outer.le (le_add_of_nonneg_right h.inner.le) hn.unit
    h.tiny.up₃.unit h.tiny.up₂.unit
    (h.tiny.up₃.chord_dot h.tiny.up₂ hn (Or.inl ⟨h.tiny.mixed.2.1.le, h₃⟩))

theorem Patch.safe_chain (h : Patch g R r a) (hz : z ∈ chain R r a) : Outside R r a z := by
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨m, hm, _, ht, rfl⟩ := h.first.positive h.inner h.tiny.zero h.tiny.first h.tiny.small hz
    exact h.safe₀ hm ht
  · obtain ⟨m, hm, ht, _, rfl⟩ := h.second.negative h.outer h.tiny.first h.tiny.second h.tiny.small hz
    exact h.safe₁ hm ht
  · obtain ⟨m, hm, ht, _, rfl⟩ := h.third.positive h.inner h.tiny.second h.tiny.third h.tiny.small hz
    exact h.safe₂ hm ht
  obtain ⟨m, hm, _, ht, rfl⟩ := h.fourth.negative h.outer h.tiny.third h.tiny.last h.tiny.small hz
  exact h.safe₃ hm ht

end UniqueCFT.Geometry.FourArc
end
