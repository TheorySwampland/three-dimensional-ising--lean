module

public import UniqueCFT.Entropy.Contact.Motion

/-! Internal unitary changes of the testing algebra preserve its join
and fix every operator in a commuting partner. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open Geometry.Wedge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : VonNeumannAlgebra H} {u : unitary (H →L[ℂ] H)}

def motion (u : unitary (H →L[ℂ] H)) : Motion H := Unitary.linearIsometryEquiv u

theorem motion_apply (u : unitary (H →L[ℂ] H)) (x : H) : motion u x = u.val x := rfl

theorem motion_symm_apply (u : unitary (H →L[ℂ] H)) (x : H) :
    (motion u).symm x = (star u.val) x := rfl

theorem motion_forward (u : unitary (H →L[ℂ] H)) (a : H →L[ℂ] H) :
    (motion u).conjStarAlgEquiv a = u.val * a * star u.val := rfl

theorem motion_backward (u : unitary (H →L[ℂ] H)) (a : H →L[ℂ] H) :
    (motion u).conjStarAlgEquiv.symm a = star u.val * a * u.val := rfl

theorem conjugate_internal (hu : u.val ∈ A) : conjugate (motion u) A = A := by
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_conjugate, motion_backward]
  constructor
  · intro hx
    have h := mul_mem (mul_mem hu hx) (star_mem hu)
    have h₀ : u.val * star u.val = 1 := u.property.2
    rwa [← mul_assoc u.val, ← mul_assoc u.val, h₀, one_mul, mul_assoc, h₀, mul_one] at h
  · exact fun hx => mul_mem (mul_mem (star_mem hu) hx) hu

theorem conjugate_partner (hu : u.val ∈ A) (h : Apart A B) :
    conjugate (motion u) B = B := by
  apply VonNeumannAlgebra.ext
  intro x
  rw [mem_conjugate, motion_backward]
  constructor
  · intro hx
    have he := VonNeumannAlgebra.mem_commutant_iff.mp (h hu) _ hx
    have h₀ : u.val * star u.val = 1 := u.property.2
    have hv := congrArg (fun z => z * star u.val) he
    change (star u.val * x * u.val * u.val) * star u.val =
      (u.val * (star u.val * x * u.val)) * star u.val at hv
    rw [← mul_assoc u.val, ← mul_assoc u.val, h₀, one_mul, mul_assoc x u.val,
      h₀, mul_one, mul_assoc _ u.val (star u.val), h₀, mul_one] at hv
    exact hv ▸ hx
  · intro hx
    rw [mul_assoc, VonNeumannAlgebra.mem_commutant_iff.mp (h hu) _ hx,
      ← mul_assoc, u.property.1, one_mul]
    exact hx

end UniqueCFT.Entropy.PulseWord.Algebra
end
