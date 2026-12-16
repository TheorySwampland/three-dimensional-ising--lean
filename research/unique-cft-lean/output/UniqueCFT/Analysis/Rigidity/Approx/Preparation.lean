module

public import UniqueCFT.Analysis.Rigidity.Approx.Complete
import Mathlib.RingTheory.LocalRing.ResidueField.Basic

/-! Formal division and preparation in the distinguished variable
indexed by none. Its regular order is read directly from the coefficients
on that axis. The division remainder has no monomial of higher degree
in this variable, irrespective of the other exponents. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries IsLocalRing

variable {σ : Type} {g : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem axis_coeff_zero (g : MvPowerSeries (Option σ) ℂ) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (residue (MvPowerSeries σ ℂ))
      (optionEquivLeft σ ℂ g)) = 0 ↔ coeff (Finsupp.single none n) g = 0 := by
  rw [PowerSeries.coeff_map,residue_eq_zero_iff,maximal_iff,
    ← coeff_zero_eq_constantCoeff_apply,coeff_coeff_optionEquivLeft,Finsupp.optionElim_zero]

theorem axis_order (hg : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    (PowerSeries.map (residue (MvPowerSeries σ ℂ)) (optionEquivLeft σ ℂ g)).order = n :=
  PowerSeries.order_eq_nat.mpr ⟨mt (axis_coeff_zero g n).mp hg,
    fun j hj => (axis_coeff_zero g j).mpr (hl j hj)⟩

theorem axis_ne_zero (hg : coeff (Finsupp.single none n) g ≠ 0) :
    PowerSeries.map (residue (MvPowerSeries σ ℂ)) (optionEquivLeft σ ℂ g) ≠ 0 := by
  intro he
  apply hg
  rw [← axis_coeff_zero,he,map_zero]

def fromPoly (p : Polynomial (MvPowerSeries σ ℂ)) : MvPowerSeries (Option σ) ℂ :=
  (optionEquivLeft σ ℂ).symm (p : PowerSeries (MvPowerSeries σ ℂ))

theorem fromPoly_coeff (p : Polynomial (MvPowerSeries σ ℂ)) (i : Option σ →₀ ℕ) :
    coeff i (fromPoly p) = coeff i.some (p.coeff (i none)) := by
  have he := coeff_coeff_optionEquivLeft (fromPoly p) (i none) i.some
  rw [fromPoly,AlgEquiv.apply_symm_apply,Polynomial.coeff_coe,Finsupp.optionElim_some] at he
  exact he.symm

variable [Finite σ]

theorem division_poly (f : MvPowerSeries (Option σ) ℂ)
    (hg : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ q, ∃ p : Polynomial (MvPowerSeries σ ℂ), f = q*g+fromPoly p ∧ p.degree < n := by
  have := formal_complete σ ℂ
  obtain ⟨q,p,h⟩ := PowerSeries.exists_isWeierstrassDivision (optionEquivLeft σ ℂ f)
    (axis_ne_zero hg)
  refine ⟨(optionEquivLeft σ ℂ).symm q,p,?_,?_⟩
  · apply (optionEquivLeft σ ℂ).injective
    rw [map_add,map_mul,fromPoly,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,
      mul_comm q]
    exact h.eq_mul_add
  have ht := h.degree_lt
  change p.degree < ↑(PowerSeries.order (PowerSeries.map (residue (MvPowerSeries σ ℂ))
    (optionEquivLeft σ ℂ g))).toNat at ht
  rwa [axis_order hg hl,ENat.toNat_natCast] at ht

theorem division (f : MvPowerSeries (Option σ) ℂ)
    (hg : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ q r₀, f = q*g+r₀ ∧ ∀ i : Option σ →₀ ℕ, coeff (i+Finsupp.single none n) r₀ = 0 := by
  obtain ⟨q,p,he,hp⟩ := division_poly f hg hl
  refine ⟨q,fromPoly p,he,fun i => ?_⟩
  rw [fromPoly_coeff,Polynomial.coeff_eq_zero_of_degree_lt,map_zero]
  apply hp.trans_le
  rw [Finsupp.add_apply,Finsupp.single_eq_same]
  exact WithBot.coe_le_coe.mpr (Nat.le_add_left _ _)

theorem preparation (hg : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ p : Polynomial (MvPowerSeries σ ℂ), ∃ u : MvPowerSeries (Option σ) ℂ,
      p.IsDistinguishedAt (maximalIdeal (MvPowerSeries σ ℂ)) ∧
      p.natDegree = n ∧ IsUnit u ∧ g = u * fromPoly p := by
  have := formal_complete σ ℂ
  obtain ⟨p,u,h⟩ := PowerSeries.exists_isWeierstrassFactorization (axis_ne_zero hg)
  refine ⟨p,(optionEquivLeft σ ℂ).symm u,h.isDistinguishedAt,?_,h.isUnit.map _,?_⟩
  · rw [h.natDegree_eq_toNat_order_map,axis_order hg hl,ENat.toNat_natCast]
  apply (optionEquivLeft σ ℂ).injective
  rw [map_mul,fromPoly,AlgEquiv.apply_symm_apply,AlgEquiv.apply_symm_apply,mul_comm u]
  exact h.eq_mul

end UniqueCFT.Rigidity.Approx
end
