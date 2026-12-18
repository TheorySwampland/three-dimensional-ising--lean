module

public import StressTensor.Affine.Rotated.Index.Basic

/-! A geometric choice of offsets with a unique representative in
each coset has the required cardinal. The translated images of the
coarse grid partition the complete microscopic lattice. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Rotated

open QFTModel.Ising3D

variable (s : ℕ) (A : Matrix (Fin 3) (Fin 3) ℤ)
    (h : A.transpose * A = (s:ℤ)^2 • (1 : Matrix (Fin 3) (Fin 3) ℤ))
    (hs : 0 < s) (S : Finset Site)
    (hrep : ∀ i : Site, ∃! r : ↥S, ∃ j : Site, i = r.val + A.mulVec j)

theorem class_eq_iff (i r : Site) :
    (Submodule.Quotient.mk i : Site ⧸ LinearMap.range A.mulVecLin) =
      Submodule.Quotient.mk r ↔ ∃ j : Site, i = r + A.mulVec j := by
  rw [Submodule.Quotient.eq]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, sub_eq_iff_eq_add'.mp hj.symm⟩
  rintro ⟨j, rfl⟩
  exact ⟨j, (add_sub_cancel_left _ _).symm⟩

include hrep

theorem class_bijective :
    Function.Bijective (fun r : ↥S =>
      (Submodule.Quotient.mk r.val : Site ⧸ LinearMap.range A.mulVecLin)) := by
  constructor
  · intro r t he
    exact (hrep r.val).unique (show ∃ j : Site, r.val = r.val + A.mulVec j from
      ⟨0, by rw [Matrix.mulVec_zero, add_zero]⟩) ((class_eq_iff A r.val t.val).mp he)
  intro q
  obtain ⟨i, rfl⟩ := Submodule.Quotient.mk_surjective (LinearMap.range A.mulVecLin) q
  obtain ⟨r, hr⟩ := (hrep i).exists
  exact ⟨r, ((class_eq_iff A i r.val).mpr hr).symm⟩

include h hs

theorem card_representatives : S.card = s^3 := by
  rw [← card_quotient s A h hs, ← Nat.card_eq_of_bijective _ (class_bijective A S hrep),
    Nat.card_eq_fintype_card, Fintype.card_coe]

theorem injective_representatives :
    Function.Injective (fun p : ↥S × Site => p.1.val + A.mulVec p.2) := by
  rintro ⟨r,i⟩ ⟨t,j⟩ he
  change r.val + A.mulVec i = t.val + A.mulVec j at he
  have hr : r = t := (hrep (r.val + A.mulVec i)).unique ⟨i,rfl⟩ ⟨j,he⟩
  subst t
  exact Prod.ext rfl (injective_mulVec s A h hs (add_left_cancel he))

def representativeEquiv : ↥S × Site ≃ Site :=
  Equiv.ofBijective (fun p : ↥S × Site => p.1.val + A.mulVec p.2) <|
    ⟨injective_representatives s A h hs S hrep, fun i => by
      obtain ⟨r, j, he⟩ := (hrep i).exists
      exact ⟨(r,j), he.symm⟩⟩

theorem representativeEquiv_apply (p : ↥S × Site) :
    representativeEquiv s A h hs S hrep p = p.1.val + A.mulVec p.2 := rfl

end StressTensor.Affine.Rotated
end
