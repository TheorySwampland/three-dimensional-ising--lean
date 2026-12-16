module

public import IsingI.PositiveCurrent.Basic

/-!
# Counting homogeneous spin constraints

The fair-spin probability of two sets of homogeneous constraints satisfies
the lattice inequality. We count the pairs in each fiber of the XOR map
by translating an arbitrary witness to the origin.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V : Type}

/-- Pointwise XOR on spin configurations. -/
def spinXor (σ τ : V → Bool) : V → Bool := fun v => σ v ^^ τ v

lemma spinXor_self_left (σ τ : V → Bool) : spinXor σ (spinXor σ τ) = τ := by
  funext v
  simp only [spinXor]
  cases σ v <;> cases τ v <;> rfl

lemma spinXor_cancel_right (σ τ δ : V → Bool) :
    spinXor (spinXor σ δ) (spinXor τ δ) = spinXor σ τ := by
  funext v
  simp only [spinXor]
  cases σ v <;> cases τ v <;> cases δ v <;> rfl

/-- Translation by a fixed spin configuration. -/
def spinShift (σ : V → Bool) : (V → Bool) ≃ (V → Bool) :=
  ⟨spinXor σ, spinXor σ, spinXor_self_left σ, spinXor_self_left σ⟩

/-- Closure under pointwise XOR. Spin equality constraints have this property. -/
def XorClosed (P : (V → Bool) → Prop) : Prop :=
  ∀ σ τ, P σ → P τ → P (spinXor σ τ)

lemma XorClosed.and {P Q : (V → Bool) → Prop} (hp : XorClosed P) (hq : XorClosed Q) :
    XorClosed (fun σ => P σ ∧ Q σ) :=
  fun σ τ hs ht => ⟨hp σ τ hs.1 ht.1, hq σ τ hs.2 ht.2⟩

variable [Fintype V] [DecidableEq V]

/-- Fair-spin probability of a constraint. -/
def spinFraction (P : (V → Bool) → Prop) : ℝ :=
  Graph.spinAvg fun σ => if P σ then 1 else 0

lemma spinFraction_nonneg (P : (V → Bool) → Prop) : 0 ≤ spinFraction P := by
  unfold spinFraction Graph.spinAvg
  refine div_nonneg (Finset.sum_nonneg fun σ _ => ?_) (by positivity)
  split <;> norm_num

lemma spinFraction_pos {P : (V → Bool) → Prop} (h : ∃ σ, P σ) : 0 < spinFraction P := by
  obtain ⟨σ, hσ⟩ := h
  unfold spinFraction Graph.spinAvg
  refine div_pos (Finset.sum_pos' (fun τ _ => ?_) ⟨σ, Finset.mem_univ _, ?_⟩) (by positivity)
  · split <;> norm_num
  · simp [hσ]

private lemma spin_fiber_le {P Q R S : (V → Bool) → Prop}
    (hp : XorClosed P) (hq : XorClosed Q)
    (hr : ∀ σ τ, P σ → Q τ → R (spinXor σ τ))
    (hs : ∀ σ, P σ → Q σ → S σ) (δ : V → Bool) :
    (∑ σ, (if P σ then (1 : ℝ) else 0) * (if Q (spinXor σ δ) then 1 else 0)) ≤
      ∑ σ, (if R δ then (1 : ℝ) else 0) * (if S σ then 1 else 0) := by
  by_cases h : ∃ τ, P τ ∧ Q (spinXor τ δ)
  · obtain ⟨τ, hτ, hqτ⟩ := h
    have hrδ : R δ := by simpa only [spinXor_self_left] using hr τ _ hτ hqτ
    rw [← Equiv.sum_comp (spinShift τ)
      (fun σ => (if R δ then (1 : ℝ) else 0) * (if S σ then 1 else 0))]
    refine Finset.sum_le_sum fun σ _ => ?_
    by_cases hσ : P σ ∧ Q (spinXor σ δ)
    · have hsσ : S (spinShift τ σ) :=
        hs _ (hp τ σ hτ hσ.1) (by
          change Q (spinXor τ σ)
          simpa only [spinXor_cancel_right] using hq _ _ hqτ hσ.2)
      simp [hσ.1, hσ.2, hrδ, hsσ]
    · simp only [ite_eq_left hrδ, one_mul]
      split_ifs <;> norm_num; grind
  · refine Finset.sum_le_sum fun σ _ => ?_
    have hσ : ¬ (P σ ∧ Q (spinXor σ δ)) := fun hc => h ⟨σ, hc⟩
    split_ifs <;> norm_num <;> grind

/-- Lattice inequality for spin counts, with weaker constraints allowed
on the target of the XOR map and the intersection. -/
lemma spinFraction_mul_le {P Q R S : (V → Bool) → Prop}
    (hp : XorClosed P) (hq : XorClosed Q)
    (hr : ∀ σ τ, P σ → Q τ → R (spinXor σ τ))
    (hs : ∀ σ, P σ → Q σ → S σ) :
    spinFraction P * spinFraction Q ≤ spinFraction R * spinFraction S := by
  unfold spinFraction Graph.spinAvg
  rw [div_mul_div_comm, div_mul_div_comm]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [Finset.sum_mul, Finset.sum_mul]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext σ
    rw [← Equiv.sum_comp (spinShift σ)]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun δ _ => spin_fiber_le hp hq hr hs δ

end UniqueCFT.Mixing

end
