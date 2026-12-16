module

public import UniqueCFT.Analysis.Rigidity.Approx.Same
public import Mathlib.RingTheory.MvPowerSeries.Derivative

/-! The formal chain rule under a centered change of variables.
Check the polynomial identity and read the coefficient at each
degree after truncating the input one degree further. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Gradient

open MvPowerSeries Approx

variable {σ τ : Type} [Fintype σ] {a : σ → MvPowerSeries τ ℂ}

private theorem chain_variable (ha : HasSubst a) (i : τ) (k : σ) :
    pderiv i (subst a (X k : MvPowerSeries σ ℂ)) =
      ∑ j, subst a (pderiv j (X k : MvPowerSeries σ ℂ)) * pderiv i (a j) := by
  classical
  rw [Finset.sum_eq_single k,subst_X ha,pderiv_X_self,← substAlgHom_apply ha,map_one,one_mul]
  · intro j _ hj
    rw [pderiv_X_of_ne hj.symm,← substAlgHom_apply ha,map_zero,zero_mul]
  simp

private theorem chain_polynomial (ha : HasSubst a) (i : τ) (f : MvPolynomial σ ℂ) :
    pderiv i (subst a (f : MvPowerSeries σ ℂ)) =
      ∑ j, subst a (pderiv j (f : MvPowerSeries σ ℂ)) * pderiv i (a j) := by
  induction f using MvPolynomial.induction_on with
  | C z =>
    rw [MvPolynomial.coe_C,subst_C,pderiv_C]
    exact (Finset.sum_eq_zero fun _ _ => by
      rw [pderiv_C,← substAlgHom_apply ha,map_zero,zero_mul]).symm
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add,subst_add ha,map_add,hp,hq,add_mul,Finset.sum_add_distrib]
  | mul_X p k hp =>
    rw [MvPolynomial.coe_mul,MvPolynomial.coe_X,subst_mul ha,Derivation.leibniz,
      smul_eq_mul,smul_eq_mul,hp,chain_variable ha,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,subst_add ha,subst_mul ha,
      subst_mul ha,add_mul,mul_assoc,mul_assoc]

private theorem same_derivative {n : ℕ} {f g : MvPowerSeries τ ℂ}
    (h : Same (n+1) f g) (i : τ) : Same n (pderiv i f) (pderiv i g) := by
  intro d hd
  rw [coeff_pderiv,coeff_pderiv,h _ (by rw [map_add,Finsupp.degree_single]; omega)]

theorem pderiv_subst [Finite τ] (ha : ∀ j, constantCoeff (a j) = 0) (i : τ)
    (f : MvPowerSeries σ ℂ) :
    pderiv i (subst a f) = ∑ j, subst a (pderiv j f) * pderiv i (a j) := by
  ext d
  let n := d.degree+1
  have hd : d.degree < n := Nat.lt_succ_self _
  let p := truncTotal (n+1) f
  have h : Same (n+1) f (p : MvPowerSeries σ ℂ) := by
    intro e he
    rw [MvPolynomial.coeff_coe]
    exact (coeff_truncTotal f he).symm
  rw [same_derivative (h.subst_right ha) i d hd,
    chain_polynomial (hasSubst_of_constantCoeff_zero ha),map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  exact (((same_derivative h j).subst_right ha).mul (Same.refl n (pderiv i (a j))) d hd).symm

end UniqueCFT.Rigidity.Gradient
end
