module

public import UniqueCFT.Analysis.Rigidity.Gradient.Section
public import UniqueCFT.Analysis.Rigidity.Arc.Derivative

/-! A section chosen only in the finite quotient is sufficient for
both polynomial division tests. No coefficient field in the original
discrete valuation ring is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open IsLocalRing Polynomial

variable {B : Type} [CommRing B] [IsDomain B] [IsDiscreteValuationRing B]
    {n : ℕ} {π : B} (hπ : Irreducible π)
    (s : ResidueField B →+* Slice B n)
    (hs : ∀ x, ∃ y : B, residue B y = x ∧ Ideal.Quotient.mk _ y = s x)

abbrev point (n : ℕ) (x : B) : Slice B n := Ideal.Quotient.mk _ x

abbrev evalAt (π : B) : (ResidueField B)[X] →+* Slice B n :=
  eval₂RingHom s (point n π)

theorem point_eq (x y : B) (n : ℕ) (hπ : Irreducible π) :
    point n x = point n y ↔ π^(n+1) ∣ x-y := by
  rw [point,point,Ideal.Quotient.eq,hπ.maximalIdeal_eq,Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

include hs in
theorem reduce_section (c : ResidueField B) : reduce B n (s c) = c := by
  obtain ⟨b,hb,he⟩ := hs c
  rw [←he,reduce_mk,hb]

include hπ hs in
theorem reduce_eval (p : (ResidueField B)[X]) :
    reduce B n (evalAt s π p) = p.coeff 0 := by
  have hz : reduce B n (point n π) = 0 := by
    rw [point,reduce_mk,residue_eq_zero_iff,hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
  change reduce B n (eval₂ s (point n π) p) = _
  rw [hom_eval₂,hz,eval₂_at_zero,RingHom.comp_apply,reduce_section s hs]

include hπ hs in
theorem approximate (k : ℕ) (x : B) :
    ∃ (p : (ResidueField B)[X]) (y : B),
      evalAt s π p = point n y ∧ π^k ∣ x-y := by
  induction k generalizing x with
  | zero =>
    refine ⟨0,0,?_,?_⟩
    · rw [map_zero,point,map_zero]
    rw [pow_zero]
    exact one_dvd _
  | succ k ih =>
    obtain ⟨c,hc,he⟩ := hs (residue B x)
    have hu : x-c ∈ maximalIdeal B := by
      rw [←residue_eq_zero_iff,map_sub,hc,sub_self]
    rw [hπ.maximalIdeal_eq,Ideal.mem_span_singleton] at hu
    obtain ⟨y,hy⟩ := hu
    obtain ⟨p,z,hz,hd⟩ := ih y
    refine ⟨C (residue B x)+X*p,c+π*z,?_,?_⟩
    · have ht : evalAt s π (C (residue B x)) = s (residue B x) := eval₂_C _ _
      have hx : evalAt s π X = point n π := eval₂_X _ _
      rw [map_add,map_mul,ht,hx,hz,point,point,point,map_add,map_mul,he]
    rw [pow_succ',←sub_sub,hy,←mul_sub]
    exact mul_dvd_mul_left _ hd

include hπ hs in
theorem retain_order (k : ℕ) (hk : k ≤ n+1) (p : (ResidueField B)[X]) (y : B)
    (he : evalAt s π p = point n y) (hy : π^k ∣ y) :
    X^k ∣ p := by
  induction k generalizing p y with
  | zero => rw [pow_zero]; exact one_dvd _
  | succ k ih =>
    have hz : p.coeff 0 = 0 := by
      rw [←reduce_eval hπ s hs,he,point,reduce_mk,residue_eq_zero_iff,
        hπ.maximalIdeal_eq,Ideal.mem_span_singleton]
      exact (dvd_pow_self _ (Nat.succ_ne_zero k)).trans hy
    obtain ⟨q,rfl⟩ := X_dvd_iff.mpr hz
    obtain ⟨z,hz'⟩ := Ideal.Quotient.mk_surjective (evalAt s π q)
    have hx : evalAt s π X = point n π := eval₂_X _ _
    rw [map_mul,hx,←hz',point,←map_mul] at he
    have hd := (point_eq (π*z) y n hπ).mp he
    have ht := dvd_add ((pow_dvd_pow π hk).trans hd) hy
    rw [sub_add_cancel,pow_succ',mul_dvd_mul_iff_left hπ.ne_zero] at ht
    rw [pow_succ']
    exact mul_dvd_mul_left _ (ih (Nat.le_of_succ_le hk) q z hz'.symm ht)

end UniqueCFT.Rigidity.Gradient
end
