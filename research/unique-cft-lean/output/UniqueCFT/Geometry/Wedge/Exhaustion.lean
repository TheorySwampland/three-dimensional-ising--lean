module

public import UniqueCFT.Geometry.Wedge.Offset
public import UniqueCFT.Geometry.RayCut.Region
import Mathlib.Tactic.Linarith

/-!
# Vertical exhaustion of a truncated cone

One half-height tube and its vertical translate fit in the original
tube. Translates by all nonnegative amounts cover the enclosing cone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.RayCut

open Wedge Set

variable {a b : ℝ}

theorem tube_nonempty (ha : 0 < a) (hb : 0 < b) : (tube a a b).Nonempty := by
  refine ⟨(a/2,0,b/2),?_,?_,?_,?_⟩ <;> simp only [depth, height, zero_pow (by decide : 2 ≠ 0),
    zero_div, sub_zero] <;> linarith

theorem half_translate (a b : ℝ) (hb : 0 ≤ b) :
    nullMove 0 0 (b/2) '' tube a a (b/2) ⊆ tube a a b := by
  rintro _ ⟨p,hp,rfl⟩
  simpa only [add_halves] using vertical_mem hp (div_nonneg hb zero_le_two)

theorem tube_translate_open (a b z : ℝ) : IsOpen (nullMove 0 0 z '' tube a a b) := by
  have he : nullMove 0 0 z '' tube a a b = nullMove 0 0 (-z) ⁻¹' tube a a b := by
    ext p
    constructor
    · rintro ⟨q,hq,rfl⟩
      simpa [nullMove] using hq
    · exact fun hp => ⟨_, hp, by simp [nullMove]⟩
  rw [he]
  exact (isOpen_tube _ _ _).preimage (vertical_continuous _)

theorem vertical_cover (ha : 0 < a) (hb : 0 < b)
    {p : Point} (hp : p ∈ region (quad a⁻¹)) :
    ∃ z : ℝ, 0 ≤ z ∧ p ∈ nullMove 0 0 z '' tube a a b := by
  rw [region_quad ha] at hp
  have hd : 0 < depth a p := sub_pos.mpr hp.2.1
  have hs : depth a p < a := sub_lt_self _ hp.1
  have hh : 0 < height a p := by
    apply sub_pos.mpr
    rw [div_lt_iff₀ hd]
    simpa only [depth, sub_zero] using! hp.2.2
  let z := max 0 (height a p-b/2)
  let q := nullMove 0 0 (-z) p
  have he : height a q = height a p - z := by
    simp [q, height, depth, nullMove]
    ring
  refine ⟨z, le_max_left _ _, q, ⟨hd,hs,?_,?_⟩, by simp [q, nullMove]⟩
  · rw [he, sub_pos]
    exact max_lt hh (sub_lt_self _ (half_pos hb))
  · rw [he]
    have hz : height a p-b/2 ≤ z := le_max_right _ _
    linarith

end UniqueCFT.Geometry.RayCut
end
