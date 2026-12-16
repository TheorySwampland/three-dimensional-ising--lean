module

public import IsingI.Wired.Restriction

/-! Reduction of a finite-volume magnetization with a signed field to
a smaller induced graph. Pinning the exterior into the plus state may
change fields only at vertices touching the removed region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Overlap

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]
    {K : V → V → ℝ} {J : W → W → ℝ}

/-- Relabeling a finite set of vertices preserves the signed-field mean. -/
theorem mean_relabel (e : W ≃ V) (g : V → ℝ) (x : W)
    (hJ : ∀ i j, K (e i) (e j) = J i j) :
    mean K g (e x) = mean J (g ∘ e) x := by
  let F : (V → Bool) ≃ (W → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hmass (σ : V → Bool) : mass K g σ = mass J (g ∘ e) (F σ) := by
    unfold mass hamiltonian
    congr 2
    · rw [← e.sum_comp (fun i => ∑ j, K i j * sgn (σ i) * sgn (σ j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp (fun j => K (e i) j * sgn (σ (e i)) * sgn (σ j))]
      exact Finset.sum_congr rfl fun j _ => by rw [hJ]; rfl
    · exact (e.sum_comp (fun i => g i * sgn (σ i))).symm
  unfold mean average part
  congr 1
  · rw [← F.sum_comp (fun σ => mass J (g ∘ e) σ * sgn (σ x))]
    exact Finset.sum_congr rfl fun σ _ => by rw [hmass]; rfl
  · rw [← F.sum_comp (mass J (g ∘ e))]
    exact Finset.sum_congr rfl fun σ _ => hmass σ

/-- An estimate uniform over all exterior fields on the smaller graph
also bounds the original mean. Neither field has a sign restriction.
Only the couplings of the ambient graph are required to be ferromagnetic. -/
theorem mean_le_of_induced (e : W ↪ V) (hK : ∀ i j, 0 ≤ K i j)
    (hJ : ∀ i j, K (e i) (e j) = J i j)
    (P : W → Prop)
    (hcut : ∀ i, P i → ∀ v, v ∉ Set.range e → K v (e i) + K (e i) v = 0)
    (g : V → ℝ) (h : W → ℝ) (he : ∀ i, P i → g (e i) = h i)
    (x : W) {L : ℝ} (hb : ∀ f, (∀ i, P i → f i = h i) → mean J f x ≤ L) :
    mean K g (e x) ≤ L := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall : Function.Surjective e
    · let E := Equiv.ofBijective e ⟨e.injective, hall⟩
      exact (mean_relabel E g x hJ).trans_le (hb _ he)
    obtain ⟨v, hv⟩ := not_forall.mp hall
    have hne (i : W) : e i ≠ v := fun hi => hv ⟨i, hi⟩
    let e' : W ↪ {j : V // j ≠ v} :=
      ⟨fun i => ⟨e i, hne i⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
    have hsmall : Fintype.card {j : V // j ≠ v} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := v) (by simp)
    apply (IsingI.mean_le_pinMean_plus hK g v (e x)).trans
    rw [pinMean_other _ _ _ _ _ (hne x)]
    refine ih _ hsmall (K := removedCoupling K v) e' (fun i j => hK i.val j.val)
      (fun i j => hJ i j) ?_ (removedField K g v true) ?_ rfl
    · intro i hi u hu
      apply hcut i hi u.val
      rintro ⟨j, hj⟩
      exact hu ⟨j, Subtype.ext hj⟩
    · intro i hi
      change g (e i) + (K v (e i) + K (e i) v) * sgn true = h i
      rw [he i hi, hcut i hi v hv, zero_mul, add_zero]

end UniqueCFT.Overlap
end
