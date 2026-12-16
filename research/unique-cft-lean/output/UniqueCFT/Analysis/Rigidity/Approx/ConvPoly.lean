module

public import UniqueCFT.Analysis.Rigidity.Approx.Division
import Mathlib.Data.Fintype.BigOperators

/-! The coefficient series of a polynomial remainder converge with
the same radius. A fixed coefficient costs the inverse of the radius
raised to the corresponding power. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} [Finite σ] {p : Polynomial (MvPowerSeries σ ℂ)}
    {f g : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem Conv.fromPoly_coeff (h : Conv (fromPoly p)) (j : ℕ) : Conv (p.coeff j) := by
  classical
  let _ := Fintype.ofFinite σ
  obtain ⟨r,hr,A,hA⟩ := h
  refine ⟨r,hr,A/r^j,fun t => ?_⟩
  let u (d : σ →₀ ℕ) := d.optionElim j
  have hi : Function.Injective u := by
    intro x y hxy
    simpa only [u,Finsupp.some_optionElim] using congrArg Finsupp.some hxy
  have he (d : σ →₀ ℕ) : Finsupp.degree (u d) = Finsupp.degree d + j := by
    rw [Finsupp.degree_eq_sum,Finsupp.degree_eq_sum,Fintype.sum_option,add_comm]
    simp only [u,Finsupp.optionElim_apply_none,Finsupp.optionElim_apply_some]
  have ht := hA (t.image u)
  rw [Finset.sum_image hi.injOn] at ht
  rw [le_div_iff₀ (pow_pos hr j),Finset.sum_mul]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) ht
  intro d _
  rw [mul_assoc,← pow_add,he,Approx.fromPoly_coeff]
  simp only [u,Finsupp.optionElim_apply_none,Finsupp.some_optionElim]

omit [Finite σ] in
theorem remainder_low (hp : p.degree < n) (i : Option σ →₀ ℕ) :
    coeff (i+Finsupp.single none n) (fromPoly p) = 0 := by
  rw [fromPoly_coeff,Polynomial.coeff_eq_zero_of_degree_lt,map_zero]
  apply hp.trans_le
  rw [Finsupp.add_apply,Finsupp.single_eq_same]
  exact WithBot.coe_le_coe.mpr (Nat.le_add_left _ _)

theorem Conv.division_poly (hf : Conv f) (hg : Conv g)
    (hc : coeff (Finsupp.single none n) g ≠ 0)
    (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∃ q, ∃ p : Polynomial (MvPowerSeries σ ℂ), Conv q ∧
      (∀ j, Conv (p.coeff j)) ∧ f = q*g + fromPoly p ∧ p.degree < n := by
  obtain ⟨q,p,he,hp⟩ := Approx.division_poly f hc hl
  obtain ⟨hq,hr⟩ := hf.quotient hg hc hl he (remainder_low hp)
  exact ⟨q,p,hq,hr.fromPoly_coeff,he,hp⟩

end UniqueCFT.Rigidity.Approx
end
