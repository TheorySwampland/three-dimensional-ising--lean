module

public import UniqueCFT.Analysis.Rigidity.Approx.ConvPoly

/-! For a convergent regular input the formal distinguished factor
also has convergent coefficients. Divide the leading power of the
last variable by the input and recover the inverse unit and remainder. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ : Type} [Finite σ] {g : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem Conv.preparation_full (hg : Conv g)
    (hc : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ p : Polynomial (MvPowerSeries σ ℂ), ∃ u : MvPowerSeries (Option σ) ℂ,
      IsUnit u ∧ g = u * fromPoly p ∧ p.IsDistinguishedAt (maximalIdeal _) ∧
      p.natDegree = n ∧ (∀ j, Conv (p.coeff j)) ∧ Conv u := by
  obtain ⟨p,u,hp,hn,hu,he⟩ := Approx.preparation hc hl
  let q : MvPowerSeries (Option σ) ℂ := ↑hu.unit⁻¹
  have hv : q*u = 1 := hu.val_inv_mul
  have hx : q*g = fromPoly p := by rw [he,← mul_assoc,hv,one_mul]
  let R := Polynomial.X^n - p
  have hr : R.degree < n := by
    have hm : (Polynomial.X^n : Polynomial (MvPowerSeries σ ℂ)).degree = p.degree := by
      rw [Polynomial.degree_X_pow,Polynomial.degree_eq_natDegree hp.monic.ne_zero,hn]
    refine (Polynomial.degree_sub_lt_left hm (Polynomial.monic_X_pow n).ne_zero ?_).trans_eq
      (Polynomial.degree_X_pow n)
    rw [(Polynomial.monic_X_pow n).leadingCoeff,hp.monic.leadingCoeff]
  have hd : MvPowerSeries.X none ^ n = q*g + fromPoly R := by
    rw [hx]
    apply (optionEquivLeft σ ℂ).injective
    rw [map_pow,optionEquivLeft_X_none,map_add,fromPoly,fromPoly,AlgEquiv.apply_symm_apply,
      AlgEquiv.apply_symm_apply]
    unfold R
    rw [Polynomial.coe_sub,Polynomial.coe_pow,Polynomial.coe_X,add_sub_cancel]
  have hq := (((Conv.X none).pow n).quotient hg hc hl hd (remainder_low hr)).1
  have hP : Conv (fromPoly p) := hx ▸ hq.mul hg
  refine ⟨p,u,hu,he,hp,hn,hP.fromPoly_coeff,?_⟩
  have hq₀ : coeff (Finsupp.single none 0) q ≠ 0 := by
    rw [Finsupp.single_zero,coeff_zero_eq_constantCoeff_apply,← isUnit_iff_ne_zero,
      ← isUnit_iff_constantCoeff]
    exact IsUnit.of_mul_eq_one _ hv
  exact (Conv.one.quotient hq hq₀ (by simp) (q := u) (p := 0)
    (by rw [add_zero,mul_comm,hv]) (by simp)).1

theorem Conv.preparation (hg : Conv g)
    (hc : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ p : Polynomial (MvPowerSeries σ ℂ), ∃ u : MvPowerSeries (Option σ) ℂ,
      IsUnit u ∧ g = u * fromPoly p ∧ p.Monic ∧ ∀ j, Conv (p.coeff j) := by
  obtain ⟨p,u,hu,he,hp,_,hpc,_⟩ := hg.preparation_full hc hl
  exact ⟨p,u,hu,he,hp.monic,hpc⟩

end UniqueCFT.Rigidity.Approx
end
