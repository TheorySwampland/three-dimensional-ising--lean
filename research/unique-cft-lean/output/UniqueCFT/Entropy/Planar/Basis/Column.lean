module

public import UniqueCFT.Entropy.Planar.Basis.Phase

/-! A partially normalized column, inside a residual projection R,
which already covers the desired range of a. The unfilled initial
projection is a scalar in the abelian corner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

open Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q R a u v : Op H} {S : VonNeumannAlgebra H}

structure Column (Q R a : Op H) (S : VonNeumannAlgebra H) (u : Op H) : Prop where
  mem : u ∈ S
  left : R * u = u
  right : u * Q = u
  partial_eq : u * star u * u = u
  covers : u * star u * a = a

def defect (Q u : Op H) : Op H := Q - star u * u

namespace Column

theorem of_phase (ha : a ∈ S) (hr : R * a = a) (hq : a * Q = a) :
    Column Q R a S (phase a) :=
  ⟨phase_mem ha, mul_phase_eq hr, phase_mul_eq hq, phase_partial a, range_phase a⟩

variable (h : Column Q R a S u)
include h

theorem defect_mem (hm : Q ∈ S) : defect Q u ∈ S :=
  sub_mem hm (mul_mem (star_mem h.mem) h.mem)

theorem defect_left (hq : IsStarProjection Q) : Q * defect Q u = defect Q u := by
  rw [defect, mul_sub, hq.isIdempotentElem.eq, ← mul_assoc, supported_star hq h.right]

theorem defect_right (hq : IsStarProjection Q) : defect Q u * Q = defect Q u := by
  rw [defect, sub_mul, hq.isIdempotentElem.eq, mul_assoc, h.right]

theorem mul_defect : u * defect Q u = 0 := by
  rw [defect, mul_sub, h.right, ← mul_assoc, h.partial_eq, sub_self]

omit h in
theorem defect_star (hq : IsStarProjection Q) (u : Op H) :
    star (defect Q u) = defect Q u := by
  rw [defect, star_sub, star_mul, star_star, hq.isSelfAdjoint.star_eq]

theorem defect_mul_star (hq : IsStarProjection Q) : defect Q u * star u = 0 := by
  simpa only [defect_star hq] using star_zero_of_mul h.mul_defect

theorem defect_projection (hq : IsStarProjection Q) : IsStarProjection (defect Q u) := by
  refine isStarProjection_iff'.mpr ⟨?_, defect_star hq u⟩
  change defect Q u * (Q - star u * u) = _
  rw [mul_sub, h.defect_right hq, ← mul_assoc, h.defect_mul_star hq, zero_mul, sub_zero]

theorem zero_of_defect (hq : IsStarProjection Q) (hv : v * defect Q u = v) : u * star v = 0 := by
  have he := supported_star (h.defect_projection hq) hv
  rw [← he, ← mul_assoc, h.mul_defect, zero_mul]

/-- A new column with disjoint initial support automatically has
orthogonal final support, by commutation on the corner. -/
theorem disjoint (hm : Q ∈ S) (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hv : v ∈ S) (hd : v * defect Q u = v) : star u * v = 0 := by
  have hvq : v * Q = v := by
    rw [← hd, mul_assoc, h.defect_right hq]
  have he := corner_commute hc (mul_mem (star_mem h.mem) hv) (h.defect_mem hm)
    (by rw [← mul_assoc, supported_star hq h.right]) (by rw [mul_assoc, hvq])
    (h.defect_left hq) (h.defect_right hq)
  have hh := he.eq
  rw [mul_assoc, hd, ← mul_assoc (defect Q u), h.defect_mul_star hq, zero_mul] at hh
  exact hh

theorem add (hm : Q ∈ S) (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hv : v ∈ S) (hl : R * v = v) (hd : v * defect Q u = v)
    (hp : v * star v * v = v) : Column Q R a S (u + v) := by
  have h₁ := h.zero_of_defect hq hd
  have h₂ := h.disjoint hm hq hc hv hd
  have h₃ : star v * u = 0 := by simpa only [star_star] using star_zero_of_mul h₂
  have h₄ : v * star u = 0 := by simpa only [star_star] using star_zero_of_mul h₁
  have hvq : v * Q = v := by rw [← hd, mul_assoc, h.defect_right hq]
  have he : (u + v) * star (u + v) = u * star u + v * star v := by
    rw [star_add, add_mul, mul_add, mul_add, h₁, h₄, add_zero, zero_add]
  refine ⟨add_mem h.mem hv, by rw [mul_add, h.left, hl], by rw [add_mul, h.right, hvq], ?_, ?_⟩
  · rw [he, add_mul, mul_add, mul_add, h.partial_eq, hp, mul_assoc u (star u) v,
      mul_assoc v (star v) u, h₂, h₃, mul_zero, mul_zero, add_zero, zero_add]
  · have hz : star v * a = 0 := by
      rw [← h.covers, ← mul_assoc, ← mul_assoc, h₃, zero_mul, zero_mul]
    rw [he, add_mul, h.covers, mul_assoc v, hz, mul_zero, add_zero]

theorem defect_add (hm : Q ∈ S) (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hv : v ∈ S) (hd : v * defect Q u = v) :
    defect Q (u + v) = defect Q u - star v * v := by
  have h₁ := h.disjoint hm hq hc hv hd
  have h₂ : star v * u = 0 := by simpa only [star_star] using star_zero_of_mul h₁
  rw [defect, defect, star_add, add_mul, mul_add, mul_add, h₁, h₂, add_zero, zero_add,
    sub_add_eq_sub_sub]

end Column
end UniqueCFT.Entropy.Planar.Basis
end
