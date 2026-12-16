module

public import UniqueCFT.Entropy.Planar.Basis.Column

/-! Complete one column of a conditional basis. After treating each
reserve direction once, the remaining defect would place more
orthogonal columns inside a shorter block, which the rank inequality
excludes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Basis

open Polar

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Q R a u : Op H} {S : VonNeumannAlgebra H}
    {ι : Type*} [DecidableEq ι] {s : Finset ι} {v : ι → Op H}

namespace Column

variable (h : Column Q R a S u)
include h

/-- Use the available part of one direction and preserve every part
already filled. -/
theorem extend (hm : Q ∈ S) (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hm' : R ∈ S) (hr : IsStarProjection R) {x : Op H} (hx : x ∈ S) :
    ∃ u' : Op H, Column Q R a S u' ∧ defect Q u * defect Q u' = defect Q u' ∧
      R * x * defect Q u' = 0 := by
  let d := defect Q u
  let y := R * x * d
  let z := phase y
  have hz : z ∈ S := phase_mem (mul_mem (mul_mem hm' hx) (h.defect_mem hm))
  have hl : R * z = z :=
    mul_phase_eq (by rw [show y = R * x * d from rfl, ← mul_assoc, ← mul_assoc,
      hr.isIdempotentElem.eq])
  have hd : z * d = z := phase_mul_eq (by
    rw [show y = R * x * d from rfl, mul_assoc, (h.defect_projection hq).isIdempotentElem.eq])
  have hu := h.add hm hq hc hz hl hd (phase_partial y)
  have he : d * defect Q (u + z) = defect Q (u + z) := by
    rw [h.defect_add hm hq hc hz hd, mul_sub, (h.defect_projection hq).isIdempotentElem.eq,
      ← mul_assoc, supported_star (h.defect_projection hq) hd]
  refine ⟨u + z, hu, he, ?_⟩
  have ha : z * defect Q (u + z) = 0 := by
    rw [h.defect_add hm hq hc hz hd, mul_sub, hd, ← mul_assoc, phase_partial, sub_self]
  rw [← he, ← mul_assoc]
  exact (phase_mul_zero y _).mp ha

/-- A finite list suffices. In particular this step does not require
a choice of a pointwise basis in a measurable field of Hilbert spaces. -/
theorem fill (hm : Q ∈ S) (hq : IsStarProjection Q) (hc : AbelianCorner Q S)
    (hm' : R ∈ S) (hr : IsStarProjection R)
    (hv : ∀ i ∈ s, v i ∈ S) :
    ∃ w : Op H, Column Q R a S w ∧ ∀ i ∈ s, R * v i * defect Q w = 0 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨u, h, by simp⟩
  | @insert i s _ ih =>
    obtain ⟨w, hw, hk⟩ := ih (fun j hj => hv j (Finset.mem_insert_of_mem hj))
    obtain ⟨w', hw', he, hz⟩ := hw.extend hm hq hc hm' hr (hv i (Finset.mem_insert_self _ _))
    refine ⟨w', hw', fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hz
    rw [← he, ← mul_assoc, hk j hj, zero_mul]

end Column

/-- Extend a finite orthonormal system by a whole new column which
captures the residual of the prescribed operator y on Q. -/
theorem Columns.complete (h : Columns Q S s v) (hm : Q ∈ S) (hq : IsStarProjection Q)
    (hc : AbelianCorner Q S) (hr : Reserve Q S) {y : Op H} (hy : y ∈ S) :
    ∃ u : Op H, u ∈ S ∧ u * Q = u ∧ star u * u = Q ∧
      (∀ i ∈ s, star (v i) * u = 0) ∧
      (block s v + u * star u) * (y * Q) = y * Q := by
  let R := 1 - block s v
  have hrm : R ∈ S := sub_mem (one_mem _) h.block_mem
  have hrp : IsStarProjection R := h.block_projection.one_sub
  let a := R * y * Q
  have ha : a ∈ S := mul_mem (mul_mem hrm hy) hm
  have hl : R * a = a := by unfold a; rw [← mul_assoc, ← mul_assoc, hrp.isIdempotentElem.eq]
  have he : a * Q = a := by unfold a; rw [mul_assoc, hq.isIdempotentElem.eq]
  have h₀ := Column.of_phase ha hl he
  obtain ⟨w, hw⟩ := reserve_columns hm hq hr (s.card + 1)
  obtain ⟨u, hu, hfill⟩ := h₀.fill hm hq hc hrm hrp hw.mem
  have hlt : s.card < (Finset.univ : Finset (Fin (s.card + 1))).card := by simp
  have hd := h.defect_zero hw hq hc hlt (hu.defect_left hq) hfill
  refine ⟨u, hu.mem, hu.right, (sub_eq_zero.mp hd).symm, ?_, ?_⟩
  · intro i hi
    have hz : star (v i) * R = 0 := by rw [show R = 1 - block s v from rfl, mul_sub, mul_one,
      h.star_mul_block hi, sub_self]
    rw [← hu.left, ← mul_assoc, hz, zero_mul]
  · have hz : block s v * u = 0 := by
      rw [← hu.left, ← mul_assoc, show R = 1 - block s v from rfl, mul_sub, mul_one,
        h.block_projection.isIdempotentElem.eq, sub_self, zero_mul]
    have hleft : star u * block s v = 0 := by
      simpa only [h.block_projection.isSelfAdjoint.star_eq] using star_zero_of_mul hz
    have hright : u * star u * R = u * star u := by
      unfold R
      rw [mul_sub, mul_one, mul_assoc, hleft, mul_zero, sub_zero]
    have hcov := hu.covers
    unfold a at hcov
    rw [← mul_assoc, ← mul_assoc, hright, mul_assoc, mul_assoc R] at hcov
    rw [add_mul, hcov]
    unfold R
    rw [sub_mul, one_mul, add_sub_cancel]

end UniqueCFT.Entropy.Planar.Basis
end
