module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Ordered scalar constraints have a common solution whenever every
pair does. The relevant cost is the perspective of a squared norm,
with increasing height as its positive denominator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Fiber

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E]
    {x y z : E} {a b k : ℝ}

private theorem weighted (u v : ℝ) (ha : 0 < a) (hb : 0 < b) :
    (u+v)^2 / (a+b) ≤ u^2 / a + v^2 / b := by
  field_simp
  nlinarith only [sq_nonneg (b*u - a*v)]

def cost (t : E → ℝ) (k : ℝ) (x y : E) : ℝ := k * (‖y-x‖^2 / (t y-t x))

variable {t : E → ℝ} {S : Set E} {l u : E → ℝ}

theorem triangle (hk : 0 ≤ k) (h : t x < t y) (h' : t y < t z) :
    cost t k x z ≤ cost t k x y + cost t k y z := by
  unfold cost
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ hk
  rw [show t z-t x = t y-t x+(t z-t y) by ring]
  refine (div_le_div_of_nonneg_right ?_
    (add_nonneg (sub_pos.mpr h).le (sub_pos.mpr h').le)).trans
      (weighted _ _ (sub_pos.mpr h) (sub_pos.mpr h'))
  have h₀ : ‖z-x‖ ≤ ‖y-x‖ + ‖z-y‖ := by
    rw [add_comm]
    exact norm_sub_le_norm_sub_add_norm_sub z y x
  exact pow_le_pow_left₀ (norm_nonneg _) h₀ 2

private def sources (S : Set E) (t l : E → ℝ) (k : ℝ) (x : E) : Set ℝ :=
  insert (l x) ((fun z => l z - cost t k z x) '' {z ∈ S | t z < t x})

theorem envelope (hk : 0 ≤ k) (hl : ∀ x ∈ S, l x ≤ u x)
    (hp : ∀ x ∈ S, ∀ y ∈ S, t x < t y → l x - u y ≤ cost t k x y) :
    ∃ w : E → ℝ, (∀ x ∈ S, w x ∈ Icc (l x) (u x)) ∧
      ∀ x ∈ S, ∀ y ∈ S, t x < t y → w x - w y ≤ cost t k x y := by
  have hm (x : E) : l x ∈ sources S t l k x := mem_insert _ _
  have he (x : E) (hx : x ∈ S) : u x ∈ upperBounds (sources S t l k x) := by
    rintro _ (rfl|⟨z,⟨hz,hzx⟩,rfl⟩)
    · exact hl x hx
    exact sub_le_comm.mp (hp z hz x hx hzx)
  have hb (x : E) (hx : x ∈ S) : BddAbove (sources S t l k x) := ⟨_,he x hx⟩
  refine ⟨fun x => sSup (sources S t l k x),fun x hx =>
    ⟨le_csSup (hb x hx) (hm x),csSup_le ⟨_,hm x⟩ (he x hx)⟩,?_⟩
  intro x hx y hy hxy
  apply sub_le_iff_le_add.mpr
  apply csSup_le ⟨_,hm x⟩
  rintro _ (rfl|⟨z,⟨hz,hzx⟩,rfl⟩)
  · exact sub_le_iff_le_add'.mp (le_csSup (hb y hy)
      (show l x - cost t k x y ∈ sources S t l k y from
        Or.inr ⟨x,⟨hx,hxy⟩,rfl⟩))
  have hv := le_csSup (hb y hy)
    (show l z - cost t k z y ∈ sources S t l k y from
      Or.inr ⟨z,⟨hz,hzx.trans hxy⟩,rfl⟩)
  linarith only [hv,triangle hk hzx hxy]

end UniqueCFT.Rigidity.Velocity.Fiber
end
