module

public import UniqueCFT.Analysis.Rigidity.Approx.Agree

/-! Formal fixed points of systems with no linear term in the
unknowns. Each step gains a degree, so the limit is defined by
stabilization of individual coefficients. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Approx.Picard

open MvPowerSeries

variable {σ τ : Type}

def step (A : σ → MvPowerSeries τ ℂ) (F : σ → MvPowerSeries σ ℂ) :
    ℕ → σ → MvPowerSeries τ ℂ :=
  fun n => (fun u : σ → MvPowerSeries τ ℂ => fun i => A i + subst u (F i))^[n] A

theorem zero_step (A : σ → MvPowerSeries τ ℂ) (F : σ → MvPowerSeries σ ℂ) :
    step A F 0 = A := rfl

theorem next_step (A : σ → MvPowerSeries τ ℂ) (F : σ → MvPowerSeries σ ℂ)
    (n : ℕ) (i : σ) : step A F (n+1) i = A i + subst (step A F n) (F i) := by
  rw [step,Function.iterate_succ_apply']
  rfl

def solution (A : σ → MvPowerSeries τ ℂ) (F : σ → MvPowerSeries σ ℂ)
    (i : σ) : MvPowerSeries τ ℂ := fun d => coeff d (step A F (d.degree+1) i)

theorem coefficient (A : σ → MvPowerSeries τ ℂ) (F : σ → MvPowerSeries σ ℂ)
    (i : σ) (d : τ →₀ ℕ) : coeff d (solution A F i) = coeff d (step A F (d.degree+1) i) := rfl

variable [Finite σ] {A : σ → MvPowerSeries τ ℂ} {F : σ → MvPowerSeries σ ℂ}
    (ha : ∀ i, constantCoeff (A i) = 0)
    (hf : ∀ i d, Finsupp.degree d < 2 → coeff d (F i) = 0)

include ha hf

theorem centered (n : ℕ) (i : σ) : constantCoeff (step A F n i) = 0 := by
  induction n generalizing i with
  | zero => rw [zero_step]; exact ha i
  | succ n ih =>
    have he : constantCoeff (F i) = 0 := hf i 0 (by simp)
    rw [next_step,map_add,ha,constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ih) ih he,add_zero]

theorem stable {n m : ℕ} (hm : n ≤ m) (i : σ) :
    Agree n (step A F n i) (step A F m i) := by
  induction n generalizing m i with
  | zero => exact fun _ he => (Nat.not_lt_zero _ he).elim
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m =>
      intro d hd
      rw [next_step,next_step,map_add,map_add]
      exact congrArg (coeff d (A i) + ·)
        (subst_step (hf i) (centered ha hf n) (centered ha hf m)
          (ih (Nat.le_of_succ_le_succ hm)) d hd)

theorem stabilized (n : ℕ) (i : σ) : Agree n (solution A F i) (step A F n i) :=
  fun d hd => (coefficient A F i d).trans (stable ha hf (show d.degree+1 ≤ n from hd) i d (Nat.lt_succ_self _))

theorem solution_zero (i : σ) : constantCoeff (solution A F i) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply,coefficient,coeff_zero_eq_constantCoeff_apply]
  exact centered ha hf _ i

theorem solution_eq (i : σ) : solution A F i = A i + subst (solution A F) (F i) := by
  ext d
  rw [coefficient,next_step,map_add,map_add]
  exact congrArg (coeff d (A i) + ·)
    (subst_step (hf i) (solution_zero ha hf) (centered ha hf d.degree) (stabilized ha hf d.degree)
      d (Nat.lt_succ_self _)).symm

end UniqueCFT.Rigidity.Approx.Picard
end
