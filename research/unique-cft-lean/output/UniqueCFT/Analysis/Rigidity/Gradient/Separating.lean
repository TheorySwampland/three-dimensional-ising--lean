module

public import UniqueCFT.Analysis.Rigidity.Gradient.JetMap

/-! Detect the first nonzero order of a nonunit while making the
prescribed coefficient subring constant along the resulting jet.
Differentiation lands in the immediately preceding quotient. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing Arc

variable {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    [CharZero (ResidueField B)]

theorem separating_jet (S : Subring B) (h : Set.InjOn (residue B) S)
    (x : B) (hx : x ≠ 0) (hn : ¬ IsUnit x) :
    ∃ (n : ℕ) (φ : B →+* Jet (ResidueField B) (n+1)),
      φ x ≠ 0 ∧ Jet.project n (φ x) = 0 ∧
      (∀ b, Jet.constant _ _ (φ b) = residue B b) ∧
      ∀ b ∈ S, Jet.dot n (φ b) = 0 := by
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible B
  obtain ⟨m,u,hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hπ
  cases m with
  | zero =>
    rw [pow_zero,mul_one] at hu
    exact (hn (hu.symm ▸ u.isUnit)).elim
  | succ n =>
    obtain ⟨s,hc,hs⟩ := coefficient_section S h (n+1)
    refine ⟨n,expansion hπ s hs,?_,?_,constant_expansion hπ s hs,?_⟩
    · rw [ne_eq,expansion_zero,hu,pow_succ,mul_comm (u : B),
        mul_dvd_mul_iff_left (pow_ne_zero _ hπ.ne_zero)]
      exact fun hd => hπ.not_isUnit (isUnit_of_dvd_unit hd u.isUnit)
    · rw [hu,map_mul,map_pow,expansion_param,map_mul,map_pow]
      have ht : Jet.project n (Jet.t (ResidueField B) (n+1)) =
          Jet.t (ResidueField B) n := rfl
      rw [ht,Jet.t_nil,mul_zero]
    intro b hb
    rw [expansion_constant hπ s hs b (hc b hb),Jet.dot_mk,Polynomial.derivative_C,map_zero]

end UniqueCFT.Rigidity.Gradient
end
