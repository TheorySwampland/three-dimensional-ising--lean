module

public import UniqueCFT.Lattice.Mirror.Action

/-!
# The two-replica expansion for a local test

An agreement pattern and one spin per site determine both replicas. For
a prescribed pattern, the Gibbs weight splits across the two sectors, so
their spins can be sampled independently at doubled couplings.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]

/-- Read the first configuration on S and the second on its complement. -/
def merge (S : Finset V) (σ τ : V → Bool) (x : V) :=
  if x ∈ S then σ x else τ x

/-- The second replica obtained from a first replica and an agreement set. -/
def mate (S : Finset V) (σ : V → Bool) : V → Bool :=
  merge S σ (fun x => !σ x)

omit [Fintype V] in
theorem mate_matching (D : Finset V) (σ τ : V → Bool) {v : V} (hv : v ∈ D) :
    mate (matching σ τ D) σ v = τ v := by
  simp only [mate, merge, matching, Finset.mem_filter, hv, true_and]
  cases σ v <;> cases τ v <;> rfl

omit [Fintype V] in
theorem mate_weight (g : Graph V E) {D S : Finset V} (hs : S ⊆ D) (σ : V → Bool) :
    weight g D σ * weight g D (mate S σ) =
      weight (doubled g) S σ * weight (doubled g) (D \ S) σ := by
  unfold Mirror.weight
  rw [← Real.exp_add, ← Real.exp_add]
  refine congrArg Real.exp (double_action g hs _ _ fun v _ => ?_)
  by_cases hv : v ∈ S <;> cases h : σ v <;> simp [mate, merge, FiniteSpin.sign, hv, h]

/-- Sampling independently on disjoint sets is equivalent to splicing
the two configurations into one uniform spin field. -/
theorem merge_avg (S : Finset V) (F : (V → Bool) → ℝ) :
    spinAvg F = spinAvg (fun σ => spinAvg (fun τ => F (merge S σ τ))) := by
  rw [spinAvg_exchange (Equiv.refl V) Sᶜ F]
  refine congrArg spinAvg (funext fun σ => congrArg spinAvg (funext fun τ => ?_))
  refine congrArg F (funext fun v => ?_)
  by_cases hv : v ∈ S <;> simp [merge, hv]

private theorem mate_expansion (D : Finset V) (K : (V → Bool) → (V → Bool) → ℝ)
    (hK : ∀ σ τ τ', (∀ v ∈ D, τ v = τ' v) → K σ τ = K σ τ') :
    (∑ S ∈ D.powerset, spinAvg (fun σ => K σ (mate S σ))) =
      2 ^ D.card * spinAvg (fun σ => spinAvg (fun τ => K σ τ)) := by
  have hsum (σ : V → Bool) : (∑ S ∈ D.powerset, K σ (mate S σ)) =
      2 ^ D.card * spinAvg (fun τ => K σ τ) := by
    rw [matching_sum σ D (fun S => K σ (mate S σ))]
    exact congrArg (_ * ·) (congrArg spinAvg (funext fun τ =>
      hK σ _ τ (fun _ => mate_matching D σ τ)))
  calc
    _ = spinAvg (fun σ => ∑ S ∈ D.powerset, K σ (mate S σ)) := by
      simp only [spinAvg, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [hsum]
      simp only [spinAvg, ← Finset.mul_sum, mul_div_assoc]

/-- Arbitrary two-replica observables admit the agreement expansion.
Only the second input must be local to D, since the first remains a
uniformly spliced spin on the entire vertex set. -/
theorem replica_expansion_of_local_right (g : Graph V E) (D : Finset V)
    (F : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ σ τ τ', (∀ v ∈ D, τ v = τ' v) → F σ τ = F σ τ') :
    (∑ S ∈ D.powerset, spinAvg (fun σ => spinAvg (fun τ =>
      weight (doubled g) S σ * weight (doubled g) (D \ S) τ *
        F (merge S σ τ) (merge S σ (fun x => !τ x))))) =
      2 ^ D.card * spinAvg (fun σ => spinAvg (fun τ =>
        weight g D σ * weight g D τ * F σ τ)) := by
  let K (σ τ : V → Bool) := weight g D σ * weight g D τ * F σ τ
  have hK (σ τ τ' : V → Bool) (he : ∀ v ∈ D, τ v = τ' v) : K σ τ = K σ τ' := by
    unfold K
    rw [weight_local g D τ τ' he, hF σ τ τ' he]
  rw [← mate_expansion D K hK]
  refine Finset.sum_congr rfl fun S hs => ?_
  rw [merge_avg S (fun σ => K σ (mate S σ))]
  refine congrArg spinAvg (funext fun σ => congrArg spinAvg (funext fun τ => ?_))
  have hm : mate S (merge S σ τ) = merge S σ (fun x => !τ x) := by
    funext v
    by_cases hv : v ∈ S <;> simp [mate, merge, hv]
  unfold K
  rw [mate_weight g (Finset.mem_powerset.mp hs), hm,
    weight_local _ S (merge S σ τ) σ (fun _ hv => ite_eq_left hv),
    weight_local _ (D \ S) (merge S σ τ) τ (fun _ hv => ite_eq_right (Finset.mem_sdiff.mp hv).2)]

/-- Local two-replica tests, in the symmetric formulation. -/
theorem replica_expansion (g : Graph V E) (D : Finset V)
    (F : (V → Bool) → (V → Bool) → ℝ)
    (hF : ∀ σ τ σ' τ', (∀ v ∈ D, σ v = σ' v) → (∀ v ∈ D, τ v = τ' v) → F σ τ = F σ' τ') :
    (∑ S ∈ D.powerset, spinAvg (fun σ => spinAvg (fun τ =>
      weight (doubled g) S σ * weight (doubled g) (D \ S) τ *
        F (merge S σ τ) (merge S σ (fun x => !τ x))))) =
      2 ^ D.card * spinAvg (fun σ => spinAvg (fun τ =>
        weight g D σ * weight g D τ * F σ τ)) :=
  replica_expansion_of_local_right g D F (fun σ τ τ' => hF σ τ σ τ' (fun _ _ => rfl))

end UniqueCFT.Mixing

end
