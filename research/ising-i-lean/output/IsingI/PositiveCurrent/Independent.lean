module

public import IsingI.PositiveCurrent.Basic

/-! Independence of uniform spins on disjoint domains. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Exchanging the spins in the second domain between two replicas is a
bijection. It turns a joint observable into a product of independent copies. -/
theorem spinAvg_mul_of_disjoint {S T : Finset V} (hST : Disjoint S T)
    {F G : (V → Bool) → ℝ}
    (hF : ∀ σ τ, (∀ v ∈ S, σ v = τ v) → F σ = F τ)
    (hG : ∀ σ τ, (∀ v ∈ T, σ v = τ v) → G σ = G τ) :
    spinAvg (fun σ => F σ * G σ) = spinAvg F * spinAvg G := by
  let swap : ((V → Bool) × (V → Bool)) → ((V → Bool) × (V → Bool)) :=
    fun p => ((fun v => if v ∈ T then p.2 v else p.1 v),
              (fun v => if v ∈ T then p.1 v else p.2 v))
  have inv : Function.Involutive swap := by
    intro p
    apply Prod.ext <;> funext v <;> by_cases hv : v ∈ T <;> simp [swap, hv]
  have hsum : (∑ p : (V → Bool) × (V → Bool), F p.1 * G p.1) =
      ∑ p : (V → Bool) × (V → Bool), F p.1 * G p.2 := by
    refine Fintype.sum_equiv (inv.toPerm swap) _ _ fun p => ?_
    change F p.1 * G p.1 = F (swap p).1 * G (swap p).2
    congr 1
    · exact hF _ _ fun v hv => by simp [swap, Finset.disjoint_left.mp hST hv]
    · exact hG _ _ fun v hv => by simp [swap, hv]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, ← Finset.sum_mul_sum] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at hsum
  rw [spinAvg, spinAvg, spinAvg, div_mul_div_comm, ← hsum]
  field_simp

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
