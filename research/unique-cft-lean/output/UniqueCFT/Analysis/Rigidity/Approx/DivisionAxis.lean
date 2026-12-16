module

public import UniqueCFT.Analysis.Rigidity.Approx.Weight
public import UniqueCFT.Analysis.Rigidity.Approx.Product

/-! Up to the distinguished degree, the anisotropic weight permits
only pure powers of the last variable. Removing the leading monomial
therefore makes every coefficient of small weight vanish. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx

open MvPowerSeries

variable {σ : Type} {f g q p : MvPowerSeries (Option σ) ℂ} {n : ℕ}

theorem axis_of_weight {i : Option σ →₀ ℕ} (hi : weight n i ≤ n) :
    i = Finsupp.single none (i none) ∧ i none ≤ n := by
  let w := fun k : Option σ => k.elim 1 (fun _ => n+1)
  have h₀ : i none ≤ weight n i := Finsupp.le_weight w (s := none) one_ne_zero i
  refine ⟨Finsupp.eq_single_iff.mpr ⟨?_,rfl⟩,h₀.trans hi⟩
  intro j hj
  cases j with
  | none => simp
  | some k =>
    have hk : n+1 ≤ weight n i := Finsupp.le_weight_of_ne_zero' w
      (Finsupp.mem_support_iff.mp hj)
    exact (Nat.not_succ_le_self n (hk.trans hi)).elim

def excessSeries (g : MvPowerSeries (Option σ) ℂ) (n : ℕ) :=
  g - monomial (Finsupp.single none n) (coeff (Finsupp.single none n) g)

theorem Conv.excess (hg : Conv g) (n : ℕ) : Conv (excessSeries g n) :=
  hg.sub (Conv.monomial _ _)

theorem excess_zero (hl : ∀ j < n, coeff (Finsupp.single none j) g = 0) :
    ∀ i, weight n i ≤ n → coeff i (excessSeries g n) = 0 := by
  intro i hi
  obtain ⟨he,hj⟩ := axis_of_weight hi
  rw [he,excessSeries,map_sub]
  rcases hj.eq_or_lt with hh|hh
  · rw [hh,coeff_monomial_same,sub_self]
  have hn : Finsupp.single (none : Option σ) (i none) ≠ Finsupp.single none n :=
    fun h => hh.ne (Finsupp.single_injective _ h)
  rw [coeff_monomial_ne hn,hl _ hh,sub_zero]

theorem quotient_identity (he : f=q*g+p)
    (hp : ∀ i, coeff (i+Finsupp.single none n) p=0) (i : Option σ →₀ ℕ) :
    coeff (i+Finsupp.single none n) f =
      coeff (Finsupp.single none n) g * coeff i q +
        coeff (i+Finsupp.single none n) (q*excessSeries g n) := by
  rw [he,map_add,hp,add_zero,excessSeries,mul_sub,map_sub,coeff_add_mul_monomial,
    mul_comm (coeff i q),add_sub_cancel]

end UniqueCFT.Rigidity.Approx
end
