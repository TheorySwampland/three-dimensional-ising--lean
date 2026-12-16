module

public import UniqueCFT.Lattice.Contact.Chart
public import UniqueCFT.Lattice.ExternalField.Ghost
public import UniqueCFT.Lattice.Wiring.Limit

/-! A free sign carrying a field profile supported in the exterior
preserves the full interior window. Correlations with that free sign
are exactly the magnetizations in the original field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Contact

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit DSS
open UniqueCFT.Mixing UniqueCFT.Wiring

variable {V : Type*} {J : V → V → ℝ} {o : Site} {r : ℕ} {a : Site → V} {h k : V → ℝ}

theorem Intact.ghost (H : Intact J a o r)
    (hk : ∀ i, latticeRadius (i - o) < r → k (a i) = 0) :
    Intact (Ghost.join J k) (fun i => some (a i)) o r := by
  refine ⟨fun i j hi hj he => H.inj i j hi hj (Option.some.inj he), H.edge, ?_⟩
  rintro i hi (_ | v) hv
  · exact ⟨hk i hi, rfl⟩
  · exact H.local_edge i hi v (fun y hy he => hv y hy (congrArg some he))

theorem Supported.ghost (hh : Supported a o r h) :
    Supported (fun i => some (a i)) o r (Ghost.field h 0) := by
  rintro (_ | v) hv
  · rfl
  · exact hh v (fun y hy he => hv y hy (congrArg some he))

private def ghostSpins : (Bool × (V → Bool)) ≃ (Option V → Bool) where
  toFun p
    | none => p.1
    | some i => if p.1 then p.2 i else !p.2 i
  invFun θ := (θ none, fun i => if θ none then θ (some i) else !θ (some i))
  left_inv p := by
    rcases p with ⟨_ | _, σ⟩ <;> simp
  right_inv θ := by
    funext i
    cases i <;> cases h : θ none <;> simp [h]

variable [Fintype V]

private theorem ghost_mass (J : V → V → ℝ) (k : V → ℝ) (b : Bool) (σ : V → Bool) :
    mass (Ghost.join J k) 0 (ghostSpins (b, σ)) = mass J k σ := by
  simp only [mass, hamiltonian, Fintype.sum_option, Ghost.join, ghostSpins,
    Equiv.coe_fn_mk, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]
  cases b <;> simp [sgn_neg, show sgn true = 1 from rfl, show sgn false = -1 from rfl,
    add_comm]

/-- The auxiliary sign can be flipped freely while its relative spins
have exactly the prescribed finite-field Gibbs law. -/
theorem ghost_correlation (J : V → V → ℝ) (k : V → ℝ) (y : V) :
    correlation (Ghost.join J k) 0 none (some y) = mean J k y := by
  let : DecidableEq (Option V) := fun i j => Classical.propDecidable (i = j)
  have he (b : Bool) (σ : V → Bool) :
      sgn (ghostSpins (b, σ) none) * sgn (ghostSpins (b, σ) (some y)) = sgn (σ y) := by
    cases b <;> simp [ghostSpins, sgn_neg, show sgn true = 1 from rfl,
      show sgn false = -1 from rfl]
  rw [correlation, average, part, ← ghostSpins.sum_comp, ← ghostSpins.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, ghost_mass, he, ← two_mul]
  exact mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)

theorem ghost_mean (J : V → V → ℝ) (h k : V → ℝ) :
    mean (Ghost.join J k) (Ghost.field h 0) none = wirePair J h k := by
  rw [Ghost.mean_eq_bias, neg_zero, Real.exp_zero, one_mul, one_mul]
  rfl

end UniqueCFT.Contact
end
