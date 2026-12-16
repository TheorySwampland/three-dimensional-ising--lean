module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution

/-! Coefficients below a prescribed total degree are preserved by
formal multiplication. A product of centered series gains one more
degree of agreement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries Finset
open scoped Classical

variable {σ τ : Type} {f g h k : MvPowerSeries τ ℂ} {n : ℕ}

def Agree (n : ℕ) (f g : MvPowerSeries τ ℂ) : Prop :=
  ∀ i, Finsupp.degree i < n → coeff i f = coeff i g

namespace Agree

theorem mul (h₁ : Agree n f g) (h₂ : Agree n h k) : Agree n (f*h) (g*k) := by
  intro d hd
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  have he := congrArg Finsupp.degree (mem_antidiagonal.mp hi)
  rw [map_add] at he
  rw [h₁ _ (by omega),h₂ _ (by omega)]

theorem mul_step (h₁ : Agree n f g) (h₂ : Agree n h k)
    (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (hh : constantCoeff h = 0) (hk : constantCoeff k = 0) :
    Agree (n+1) (f*h) (g*k) := by
  intro d hd
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun i hi => ?_
  have he := congrArg Finsupp.degree (mem_antidiagonal.mp hi)
  rw [map_add] at he
  by_cases hu : i.1.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp hu,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,hf,hg,zero_mul,zero_mul]
  by_cases hv : i.2.degree = 0
  · rw [(Finsupp.degree_eq_zero_iff _).mp hv,coeff_zero_eq_constantCoeff_apply,
      coeff_zero_eq_constantCoeff_apply,hh,hk,mul_zero,mul_zero]
  rw [h₁ _ (by omega),h₂ _ (by omega)]

theorem pow (h : Agree n f g) (m : ℕ) : Agree n (f^m) (g^m) := by
  induction m with
  | zero => rw [pow_zero,pow_zero]; exact fun _ _ => rfl
  | succ m ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem prod {a b : σ → MvPowerSeries τ ℂ} (t : Finset σ)
    (h : ∀ i, Agree n (a i) (b i)) : Agree n (∏ i ∈ t, a i) (∏ i ∈ t, b i) := by
  induction t using Finset.induction_on with
  | empty => rw [prod_empty,prod_empty]; exact fun _ _ => rfl
  | @insert i t hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i).mul ih

end Agree

namespace Picard

def term (a : σ → MvPowerSeries τ ℂ) (d : σ →₀ ℕ) :=
  d.prod fun i m => (a i)^m

variable {a b : σ → MvPowerSeries τ ℂ}

theorem term_add (a : σ → MvPowerSeries τ ℂ) (d e : σ →₀ ℕ) :
    term a (d+e) = term a d * term a e :=
  Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ u v => pow_add _ u v)

theorem term_zero (ha : ∀ i, constantCoeff (a i) = 0) {d : σ →₀ ℕ} (hd : d ≠ 0) :
    constantCoeff (term a d) = 0 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr hd
  rw [term,Finsupp.prod,map_prod]
  exact Finset.prod_eq_zero hi (by rw [map_pow,ha,zero_pow (Finsupp.mem_support_iff.mp hi)])

theorem term_agree (h : ∀ i, Agree n (a i) (b i)) (d : σ →₀ ℕ) :
    Agree n (term a d) (term b d) :=
  Agree.prod d.support (fun i => (h i).pow (d i))

theorem term_step (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (h : ∀ i, Agree n (a i) (b i)) (d : σ →₀ ℕ) (hd : 2 ≤ d.degree) :
    Agree (n+1) (term a d) (term b d) := by
  obtain ⟨u,hu,h₁⟩ := Finsupp.exists_le_degree_eq d 1 (by omega)
  obtain ⟨v,rfl⟩ := le_iff_exists_add.mp hu
  rw [map_add] at hd
  have hu' : u ≠ 0 := fun he => by rw [he,map_zero] at h₁; omega
  have hv' : v ≠ 0 := fun he => by rw [he,map_zero] at hd; omega
  rw [term_add,term_add]
  exact (term_agree h u).mul_step (term_agree h v)
    (term_zero ha hu') (term_zero hb hu') (term_zero ha hv') (term_zero hb hv')

theorem subst_step [Finite σ] {F : MvPowerSeries σ ℂ}
    (hF : ∀ d, Finsupp.degree d < 2 → coeff d F = 0)
    (ha : ∀ i, constantCoeff (a i) = 0)
    (hb : ∀ i, constantCoeff (b i) = 0)
    (h : ∀ i, Agree n (a i) (b i)) : Agree (n+1) (subst a F) (subst b F) := by
  intro e he
  rw [coeff_subst (hasSubst_of_constantCoeff_zero ha),coeff_subst (hasSubst_of_constantCoeff_zero hb)]
  apply finsum_congr
  intro d
  rcases lt_or_ge d.degree 2 with hd|hd
  · rw [hF d hd,zero_smul,zero_smul]
  exact congrArg (fun z : ℂ => coeff d F • z) (term_step ha hb h d hd e he)

end Picard
end UniqueCFT.Rigidity.Approx
end
