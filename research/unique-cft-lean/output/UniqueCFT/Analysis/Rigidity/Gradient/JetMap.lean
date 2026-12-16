module

public import UniqueCFT.Analysis.Rigidity.Gradient.Expansion

/-! The finite quotient of a DVR, with a coefficient section
specified at that order, is a univariate jet. The inverse sends
the uniformizer to the parameter and preserves the chosen section. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing Polynomial Arc

variable {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {n : ℕ} {π : B} (hπ : Irreducible π)
    (s : ResidueField B →+* Slice B n)
    (hs : ∀ x, ∃ y : B, residue B y = x ∧ Ideal.Quotient.mk _ y = s x)

include hπ in
theorem eval_zero : evalAt s π (X^(n+1)) = 0 := by
  have he : evalAt s π X = point n π := eval₂_X _ _
  rw [map_pow,he,point,←map_pow,Ideal.Quotient.eq_zero_iff_mem,
    hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

def fromJet (hπ : Irreducible π) (s : ResidueField B →+* Slice B n) :
    Jet (ResidueField B) n →+* Slice B n :=
  Ideal.Quotient.lift _ (evalAt s π) fun _ hx => by
    obtain ⟨p,rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul,eval_zero hπ s,zero_mul]

theorem fromJet_mk (p : (ResidueField B)[X]) :
    fromJet hπ s (Jet.mk n p) = evalAt s π p := rfl

include hs in
theorem fromJet_bijective : Function.Bijective (fromJet hπ s) := by
  constructor
  · intro x y
    obtain ⟨p,rfl⟩ := Jet.mk_surjective _ x
    obtain ⟨q,rfl⟩ := Jet.mk_surjective _ y
    rw [fromJet_mk,fromJet_mk,Jet.mk_eq_iff]
    intro he
    exact retain_order hπ s hs (n+1) le_rfl (p-q) 0
      (by rw [map_sub,he,sub_self,point,map_zero]) (dvd_zero _)
  intro y
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨p,u,hp,hu⟩ := approximate hπ s hs (n+1) x
  refine ⟨Jet.mk n p,?_⟩
  exact (fromJet_mk hπ s p).trans (hp.trans ((point_eq x u n hπ).mpr hu).symm)

def inverseJet : Slice B n ≃+* Jet (ResidueField B) n :=
  (RingEquiv.ofBijective (fromJet hπ s) (fromJet_bijective hπ s hs)).symm

def expansion : B →+* Jet (ResidueField B) n :=
  (inverseJet hπ s hs).toRingHom.comp (Ideal.Quotient.mk _)

theorem expansion_zero (x : B) :
    expansion hπ s hs x = 0 ↔ π^(n+1) ∣ x := by
  change inverseJet hπ s hs (point n x) = 0 ↔ _
  rw [map_eq_zero_iff _ (inverseJet hπ s hs).injective,point,Ideal.Quotient.eq_zero_iff_mem,
    hπ.maximalIdeal_eq,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

theorem inverse_mk (p : (ResidueField B)[X]) :
    inverseJet hπ s hs (evalAt s π p) = Jet.mk n p :=
  (RingEquiv.ofBijective (fromJet hπ s) (fromJet_bijective hπ s hs)).symm_apply_apply
    (Jet.mk n p)

theorem expansion_param : expansion hπ s hs π = Jet.t (ResidueField B) n := by
  have he : evalAt s π X = point n π := eval₂_X _ _
  change inverseJet hπ s hs (point n π) = _
  rw [←he,inverse_mk]
  rfl

theorem expansion_constant (b : B) (hb : s (residue B b) = point n b) :
    expansion hπ s hs b = Jet.mk n (C (residue B b)) := by
  have he : evalAt s π (C (residue B b)) = s (residue B b) := eval₂_C _ _
  change inverseJet hπ s hs (point n b) = _
  rw [←hb,←he,inverse_mk]

theorem constant_expansion (b : B) :
    Jet.constant (ResidueField B) n (expansion hπ s hs b) = residue B b := by
  obtain ⟨p,u,hp,hu⟩ := approximate hπ s hs (n+1) b
  have he : point n b = evalAt s π p := ((point_eq b u n hπ).mpr hu).trans hp.symm
  change Jet.constant _ n (inverseJet hπ s hs (point n b)) = reduce B n (point n b)
  rw [he,inverse_mk,Jet.constant_mk,reduce_eval hπ s hs]

end UniqueCFT.Rigidity.Gradient
end
