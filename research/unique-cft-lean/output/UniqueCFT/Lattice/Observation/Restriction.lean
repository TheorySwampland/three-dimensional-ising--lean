module

public import UniqueCFT.Lattice.Overlap.Terminal

/-!
Uniform estimates for observables on an induced subgraph. Conditioning on
one deleted spin only changes the fields of its neighbors. This gives a
restriction principle without requiring the observable to be monotone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical

open DSS Filter UniqueCFT.Mixing

variable {V W : Type*} [Fintype V] [Fintype W] {K : V → V → ℝ} {J : W → W → ℝ}

private theorem average_relabel (e : W ≃ V) (g : V → ℝ) (F : (W → Bool) → ℝ)
    (hJ : ∀ i j, K (e i) (e j) = J i j) :
    average K g (fun σ => F (σ ∘ e)) = average J (g ∘ e) F := by
  let R := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  have hm (σ : V → Bool) : mass K g σ = mass J (g ∘ e) (R σ) := by
    unfold mass hamiltonian
    congr 2
    · rw [← e.sum_comp (fun i => ∑ j, K i j * sgn (σ i) * sgn (σ j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← e.sum_comp (fun j => K (e i) j * sgn (σ (e i)) * sgn (σ j))]
      exact Finset.sum_congr rfl fun j _ => by rw [hJ]; rfl
    · exact (e.sum_comp (fun i => g i * sgn (σ i))).symm
  unfold average part
  congr 1
  · rw [← R.sum_comp (fun σ => mass J (g ∘ e) σ * F σ)]
    exact Finset.sum_congr rfl fun σ _ => by rw [hm]; rfl
  · rw [← R.sum_comp (mass J (g ∘ e))]
    exact Finset.sum_congr rfl fun σ _ => hm σ

/-- Reassemble a uniform bound for both possible values of a deleted spin. -/
private theorem average_le_removed (g : V → ℝ) (v : V) (F : (V → Bool) → ℝ)
    {C : ℝ}
    (hb : ∀ b, average (removedCoupling K v) (removedField K g v b)
      (fun σ => F (insertSpin v b σ)) ≤ C) :
    average K g F ≤ C := by
  have h (b : Bool) :
      (∑ σ, mass K g (insertSpin v b σ) * F (insertSpin v b σ)) ≤ C * DSS.pinPart K g v b := by
    have he := (div_le_iff₀ (part_pos _ _)).mp (hb b)
    simp only [mass_insert, mul_assoc, ← Finset.mul_sum, DSS.pinPart]
    rw [mul_left_comm C]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) he) (Real.exp_pos _).le
    congr! 2
  rw [average, div_le_iff₀ (part_pos _ _), sum_insert v, part_split K g v, mul_add]
  exact add_le_add (h true) (h false)

/-- A uniform estimate over boundary fields holds in every ambient graph
that has the given induced couplings and no extra edge to its interior. -/
theorem average_le_induced (e : W ↪ V) (hJ : ∀ i j, K (e i) (e j) = J i j)
    (P : W → Prop)
    (hcut : ∀ i, P i → ∀ v, v ∉ Set.range e → K v (e i) + K (e i) v = 0)
    (g : V → ℝ) (hg : ∀ i, P i → g (e i) = 0)
    (F : (W → Bool) → ℝ) {C : ℝ}
    (hb : ∀ f, (∀ i, P i → f i = 0) → average J f F ≤ C) :
    average K g (fun σ => F (σ ∘ e)) ≤ C := by
  generalize hn : Fintype.card V = n
  induction n using Nat.strong_induction_on generalizing V with
  | ind n ih =>
    by_cases hall : Function.Surjective e
    · let E := Equiv.ofBijective e ⟨e.injective, hall⟩
      exact (average_relabel E g F hJ).trans_le (hb _ hg)
    obtain ⟨v, hv⟩ := not_forall.mp hall
    have hne (i : W) : e i ≠ v := fun he => hv ⟨i, he⟩
    let e' : W ↪ {j : V // j ≠ v} :=
      ⟨fun i => ⟨e i, hne i⟩, fun _ _ h => e.injective (congrArg Subtype.val h)⟩
    have hsmall : Fintype.card {j : V // j ≠ v} < n := by
      rw [← hn]
      exact Fintype.card_subtype_lt (x := v) (by simp)
    refine average_le_removed g v _ (fun b => ?_)
    have he (η : {j : V // j ≠ v} → Bool) : insertSpin v b η ∘ e = η ∘ e' :=
      funext fun i => insertSpin_other v b η (e' i)
    simp only [he]
    refine ih _ hsmall (K := removedCoupling K v) e' (fun i j => hJ i j)
      ?_ (removedField K g v b) ?_ rfl
    · intro i hi u hu
      apply hcut i hi u.val
      rintro ⟨j, hj⟩
      exact hu ⟨j, Subtype.ext hj⟩
    · intro i hi
      change g (e i) + (K v (e i) + K (e i) v) * sgn b = 0
      rw [hg i hi, hcut i hi v hv, zero_mul, add_zero]

/-- Exterior terminal pinning does not change the same bound. -/
theorem pinned_le_induced [DecidableEq V] (e : W ↪ V)
    (hJ : ∀ i j, K (e i) (e j) = J i j) (P : W → Prop)
    (hcut : ∀ i, P i → ∀ v, v ∉ Set.range e → K v (e i) + K (e i) v = 0)
    (g : V → ℝ) (hg : ∀ i, P i → g (e i) = 0)
    (x : V) (a : Bool) (hx : ∀ i, P i → e i ≠ x)
    (F : (W → Bool) → ℝ) {C : ℝ}
    (hb : ∀ f, (∀ i, P i → f i = 0) → average J f F ≤ C) :
    (∑ σ, pinnedLaw K g x a σ * F (σ ∘ e)) ≤ C := by
  rw [Overlap.pinnedLaw_average]
  apply le_of_tendsto (tendsto_pinnedAverage _ _ _ _ _)
  refine Eventually.of_forall fun t => average_le_induced e hJ P hcut _ ?_ F hb
  intro i hi
  have he : e i ∉ ({x} : Finset V) := by simpa using hx i hi
  simp only [Pi.add_apply, hg i hi, patternField, dite_eq_right he, add_zero]

end UniqueCFT.Erasure
end
