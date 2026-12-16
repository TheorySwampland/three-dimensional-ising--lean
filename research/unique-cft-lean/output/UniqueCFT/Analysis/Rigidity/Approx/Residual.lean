module

public import UniqueCFT.Analysis.Rigidity.Approx.Eliminate
import Mathlib.Basic.Finite.Sigma
import Mathlib.Data.Fintype.Sigma

/-! The coefficient equations of the remainders use fewer variables.
Keeping the leading coefficient nonzero recovers every equation of the
family at any other solution of this smaller system. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open Polynomial

variable {R S : Type} [CommRing R] [CommRing S] {ι : Type}

abbrev ResidueIndex (r : ι → R[X]) := Σ i, ↥(r i).support

def residues (r : ι → R[X]) (k : ResidueIndex r) : R := (r k.1).coeff k.2

theorem eval_residual (r : ι → R[X]) (ψ : R →+* S)
    (h : ∀ k, ψ (residues r k) = 0) (y : S) (i : ι) :
    (r i).eval₂ ψ y = 0 := by
  rw [eval₂_eq_sum,Polynomial.sum]
  exact Finset.sum_eq_zero fun j hj =>
    mul_eq_zero_of_left (h ⟨i,j,hj⟩) _

theorem descend [IsDomain S] [CharZero S] (φ : R →+* S) (x : S)
    (ha : ∃ q : R[X], q.map φ ≠ 0 ∧ q.eval₂ φ x = 0)
    [Finite ι] (f : ι → R[X]) (hf : ∀ i, (f i).eval₂ φ x = 0) :
    ∃ (p : R[X]) (s : R) (J : Type) (_ : Finite J) (b : J → R),
      p.eval₂ φ x = 0 ∧ p.derivative.eval₂ φ x ≠ 0 ∧ φ s ≠ 0 ∧
      (∀ j, φ (b j) = 0) ∧
      ∀ (ψ : R →+* S) (y : S), ψ s ≠ 0 → p.eval₂ ψ y = 0 →
        (∀ j, ψ (b j) = 0) → ∀ i, (f i).eval₂ ψ y = 0 := by
  obtain ⟨p,s,u,r,hp,hd,hs,he,hr⟩ := eliminate φ x ha f hf
  refine ⟨p,s,ResidueIndex r,inferInstance,residues r,hp,hd,hs,fun j => hr j.1 j.2,?_⟩
  intro ψ y hψ hy hb i
  have hh := congrArg (eval₂ ψ y) (he i)
  rw [eval₂_mul,eval₂_C,eval₂_add,eval₂_mul,hy,zero_mul,zero_add,eval_residual r ψ hb] at hh
  exact (mul_eq_zero.mp hh).resolve_left hψ

end UniqueCFT.Rigidity.Approx
end
