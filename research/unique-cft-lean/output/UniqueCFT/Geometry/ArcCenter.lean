module

public import UniqueCFT.Geometry.ArcOrder

/-! Centers of the two positive and two negative supporting disks.
All opposite-sign pairs have center separation at least R+r. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.FourArc

variable (R r a : ℝ)

def c₀ : Plane := p₀ R r a - r • n₀ a
def c₁ : Plane := p₁ R r a - (-R) • n₁ a
def c₂ : Plane := p₂ R r a - r • n₂ a
def c₃ : Plane := p₃ R r a - (-R) • n₃ a

theorem center₀ : c₀ R r a = (R + r) • n₀ a := by
  ext <;> simp [c₀, p₀] <;> ring

theorem center₁ : c₁ R r a = (R + r) • (n₀ a + n₁ a) := by
  ext <;> simp [c₁, first_joint] <;> ring

theorem center₂ : c₂ R r a = (R + r) • (n₀ a + n₁ a - n₂ a) := by
  ext <;> simp [c₂, second_joint] <;> ring

theorem center₃ : c₃ R r a = (2 * (R + r)) • n₄ a := by
  rw [c₃, third_joint, neg_smul, sub_neg_eq_add, sub_add_cancel]

theorem edge₁ : c₁ R r a - c₀ R r a = (R + r) • n₁ a := by
  rw [center₁, center₀, smul_add, add_sub_cancel_left]

theorem edge₂ : c₁ R r a - c₂ R r a = (R + r) • n₂ a := by
  rw [center₁, center₂, smul_sub, sub_sub_cancel]

theorem edge₃ : c₃ R r a - c₂ R r a = (R + r) • n₃ a := by
  ext <;> simp [c₃, c₂, p₃, arcEnd] <;> ring

theorem center₂_end : c₂ R r a = (R+r) • ((2 : ℝ) • n₄ a - n₃ a) := by
  rw [← sub_sub_cancel (c₃ R r a) (c₂ R r a), edge₃, center₃, smul_sub, smul_smul, mul_comm 2]

theorem chord_pos : c₂ R r a - c₀ R r a = (R+r) • (n₁ a - n₂ a) := by
  rw [center₂, center₀, smul_sub, smul_add, smul_sub]
  abel

theorem chord_neg : c₃ R r a - c₁ R r a = (R+r) • (n₃ a - n₂ a) := by
  rw [← sub_sub_sub_cancel_right (c₃ R r a) (c₁ R r a) (c₂ R r a), edge₂, edge₃, smul_sub]

variable {a}

theorem Tiny.sep₁ (h : Tiny a) : (R+r)^2 ≤ square (c₁ R r a - c₀ R r a) := by
  rw [edge₁, square_smul, h.up₁.unit, mul_one]

theorem Tiny.sep₂ (h : Tiny a) : (R+r)^2 ≤ square (c₁ R r a - c₂ R r a) := by
  rw [edge₂, square_smul, h.up₂.unit, mul_one]

theorem Tiny.sep₃ (h : Tiny a) : (R+r)^2 ≤ square (c₃ R r a - c₂ R r a) := by
  rw [edge₃, square_smul, h.up₃.unit, mul_one]

theorem Tiny.sep₄ (h : Tiny a) : (R+r)^2 ≤ square (c₃ R r a - c₀ R r a) := by
  have he : square ((2 : ℝ) • n₄ a - n₀ a) =
      4 * square (n₄ a) + square (n₀ a) - 4 * dot (n₄ a) (n₀ a) := by
    simp only [square, dot, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  rw [center₃, center₀, mul_comm 2, ← smul_smul, ← smul_sub, square_smul, he,
    h.up₄.unit, h.up₀.unit]
  apply le_mul_of_one_le_right (sq_nonneg _)
  linarith only [dot_le_one h.up₄.unit h.up₀.unit]

end UniqueCFT.Geometry.FourArc
end
