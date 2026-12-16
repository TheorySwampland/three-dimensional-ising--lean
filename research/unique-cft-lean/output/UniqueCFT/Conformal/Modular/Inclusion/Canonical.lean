module

public import UniqueCFT.Conformal.Modular.Limit.Base
public import UniqueCFT.Conformal.Modular.Inclusion.Move
public import UniqueCFT.Analysis.Modular.Inclusion.Sides

/-!
# A modular assignment on the concrete net

Nonstandard algebras are assigned the identity only to make the
assignment total. Every use on a specific cut proves both cyclicity
conditions first.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Inclusion

open Geometry.Wedge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M N : VonNeumannAlgebra E} {Ω : E} {u : Motion E}

def StandardAt (M : VonNeumannAlgebra E) (Ω : E) : Prop :=
  Cyclic M Ω ∧ Cyclic M.commutant Ω

theorem StandardAt.transport (h : StandardAt M Ω) (hu : u Ω = Ω)
    (he : conjugate u M = N) : StandardAt N Ω :=
  ⟨cyclic_conjugate h.1 hu he,
    cyclic_conjugate h.2 hu (by rw [← he, conjugate_commutant])⟩

theorem standard_conjugate (M : VonNeumannAlgebra E) (hu : u Ω = Ω) :
    StandardAt (conjugate u M) Ω ↔ StandardAt M Ω := by
  have hi : u⁻¹ Ω = Ω := by
    change u.symm Ω = Ω
    exact u.injective ((u.apply_symm_apply _).trans hu.symm)
  exact ⟨fun h => h.transport hi (conjugate_inv _ _), fun h => h.transport hu rfl⟩

open Classical in
def boostAt (Ω : E) (M : VonNeumannAlgebra E) (r : ℝ) : Motion E :=
  if h : StandardAt M Ω then unitary (standard h.1 h.2) (Real.log r) else 1

theorem boostAt_eq (h : StandardAt M Ω) (r : ℝ) :
    boostAt Ω M r = unitary (standard h.1 h.2) (Real.log r) := by
  rw [boostAt, dite_eq_left h]

def canonical (Ω : E) : Geometry.Wedge.Modular E where
  vacuum := Ω
  boost := boostAt Ω
  covariant M u hu r _ := by
    by_cases h : StandardAt M Ω
    · have k := (standard_conjugate M hu).mpr h
      rw [boostAt_eq h, boostAt_eq k]
      exact unitary_covariant h.1 h.2 rfl hu k.1 k.2 _
    · have hk := mt (standard_conjugate M hu).mp h
      simp only [boostAt, dite_eq_right h, dite_eq_right hk, mul_one, mul_inv_cancel]

theorem StandardAt.realized (h : StandardAt M Ω) : Realized (canonical Ω) M :=
  ⟨h.1, h.2, fun r _ => boostAt_eq h r⟩

theorem StandardAt.halfSided (h : StandardAt M Ω) (k : StandardAt N Ω)
    (hi : ∀ t : ℝ, 0 ≤ t → conjugate (boostAt Ω M (Real.exp t)) N ≤ N) :
    HalfSided (standard h.1 h.2) (standard k.1 k.2) := by
  intro t ht x hx
  have he := hi _ ht
  rw [boostAt_eq h, Real.log_exp] at he
  have hh := (localSpace_covariant (unitary (standard h.1 h.2) t) N Ω x).mp hx
  rw [unitary_vacuum] at hh
  exact localSpace_mono he Ω hh

end UniqueCFT.Modular.Inclusion
end
