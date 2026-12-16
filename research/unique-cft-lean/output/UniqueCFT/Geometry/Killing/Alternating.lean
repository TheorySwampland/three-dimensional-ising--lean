module

public import UniqueCFT.Geometry.Killing.Difference
import Mathlib.Tactic.Abel

/-! A quadratic identity on a thick set polarizes everywhere. This also
works in characteristic two: the diagonal identity follows separately,
without dividing by two. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Killing

variable {R V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W]
    {C : Set V} {A : V →ₗ[R] V →ₗ[R] W} {L : V →ₗ[R] (V → W)}

/-- The mixed second difference of the diagonal polynomial is symmetric
polarization. Use the four vertices of a translated parallelogram. -/
theorem Thick.skew (hc : Thick C) (h : ∀ z ∈ C, A z z = 0) (x y : V) :
    A x y + A y x = 0 := by
  obtain ⟨z, hz⟩ := hc {0, x, y, x+y} (by simp)
  have h0 := h z (by simpa only [add_zero] using hz 0 (by simp))
  have hx := h _ (hz x (by simp))
  have hy := h _ (hz y (by simp))
  have hxy := h _ (hz (x + y) (by simp))
  calc
    A x y + A y x = A (z + (x+y)) (z + (x+y)) - A (z+x) (z+x) -
        A (z+y) (z+y) + A z z := by
      simp only [map_add, LinearMap.add_apply]
      abel
    _ = 0 := by rw [hxy, hx, hy, h0]; simp

/-- A bilinear map alternating on a thick set is alternating everywhere. -/
theorem Thick.alternating (hc : Thick C) (h : ∀ z ∈ C, A z z = 0) (x : V) :
    A x x = 0 := by
  obtain ⟨z, hz⟩ := hc {0, x} (by simp)
  have h0 := h z (by simpa only [add_zero] using hz 0 (by simp))
  have hx := h _ (hz x (by simp))
  calc
    A x x = A (z+x) (z+x) - A z z - (A z x + A x z) := by
      simp only [map_add, LinearMap.add_apply]
      abel
    _ = 0 := by rw [hx, h0, hc.skew h]; simp

/-- The first-order part of each solution is an alternating bilinear map. -/
theorem Invariant.alternating (hl : Invariant C L) (hc : Thick C) (a : V) :
    hl.linearPart hc a a = 0 := by
  apply hc.alternating
  intro z hz
  rw [Invariant.linearPart_apply, sub_eq_zero]
  simpa only [zero_add] using hl z hz 0

/-- The affine decomposition holds for every displacement, including
those well outside the original cone. -/
theorem Invariant.affine (hl : Invariant C L) (hc : Thick C) (a x : V) :
    L a x = L a 0 + hl.linearPart hc a x := by
  rw [Invariant.linearPart_apply]
  abel

/-- Finite-difference form of the Killing lemma. -/
theorem Invariant.decomposition (hl : Invariant C L) (hc : Thick C) :
    ∃ B : V →ₗ[R] V →ₗ[R] W, (∀ a, B a a = 0) ∧
      (∀ a x, B a x + B x a = 0) ∧ ∀ a x, L a x = L a 0 + B a x :=
  ⟨hl.linearPart hc, hl.alternating hc, hc.skew (fun a _ => hl.alternating hc a), hl.affine hc⟩

end UniqueCFT.Geometry.Killing
end
