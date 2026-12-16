module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitBalance

/-! Group balanced packets without increasing transport. The marking
may depend on a whole packet. In particular the marks need not be
linear statistics of its atoms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {ι κ E Y : Type*} [Fintype ι] [Fintype κ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {d : ℕ → ℝ} {v : ι → E} {u : κ → ι → ℝ} {r : κ → ℝ}

theorem net_group (h0 : ∀ j, net v (u j) = 0) (r : κ → ℝ) :
    net v (combine u r) = 0 := by
  rw [net_combine,net]
  simp only [h0,smul_zero,sum_const_zero]

theorem cost_group (hd : ∀ k, 0 ≤ d k) (n : ℕ) (z : ι → ℕ)
    (h0 : ∀ j, net v (u j) = 0) (hr : ∀ j, 0 ≤ r j) :
    cost d n z v (combine u r) ≤ ∑ j, r j * cost d n z v (u j) := by
  have h := cost_combine hd n z v u (fun _ => 0) hr
  have he (j : κ) : move d n z v (u j) 0 = cost d n z v (u j) := by
    simp only [move,cost,h0,ite_self,sub_zero]
  rw [show cost d n (fun _ => 0) (fun j => net v (u j)) r = 0 by
    simp only [h0,cost,flow,smul_zero,ite_self,sum_const_zero,norm_zero,mul_zero],add_zero] at h
  simpa only [he] using h

theorem Sparse.regroup {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (hs : Sparse Y) :
    ∃ M : ℕ, ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
      (d : ℕ → ℝ) (n : ℕ) (z : ι → ℕ) (v : ι → E) (w : ι → ℝ)
      (u : κ → ι → ℝ) (N : ℕ) (G : κ → Y),
      (∀ k, 0 ≤ d k) → (∀ j i, 0 ≤ u j i) → (∀ i, ∑ j, u j i = w i) →
      (∀ j, size (u j) ≤ N) → (∀ j, net v (u j) = 0) →
      0 < ∑ j, cost d n z v (u j) →
      ∃ (m : ℕ) (r : Fin m → κ → ℝ) (a : Fin m → ℝ),
        (∀ t i, 0 ≤ r t i) ∧ (∀ i, ∑ t, r t i = 1) ∧ (∀ t, size (r t) ≤ M) ∧
        (∀ t, 0 ≤ a t) ∧ (∑ t, a t) = 1 ∧
        (∀ t, net G (r t) = a t • ∑ i, G i) ∧
        (∀ t i, 0 ≤ combine u (r t) i) ∧ (∀ i, ∑ t, combine u (r t) i = w i) ∧
        (∀ t, size (combine u (r t)) ≤ M*N) ∧ (∀ t, net v (combine u (r t)) = 0) ∧
        (∀ t, cost d n z v (combine u (r t)) ≤ a t * ∑ j, cost d n z v (u j)) := by
  obtain ⟨M,h⟩ := hs.balance
  refine ⟨M,?_⟩
  intro ι κ _ _ d n z v w u N G hd hu h1 hN h0 hp
  let c := fun j => cost d n z v (u j)
  obtain ⟨m,r,hr,hr1,hm,ha,ha1,he⟩ :=
    h G c (fun j => cost_nonneg hd n z v (u j)) hp
  refine ⟨m,r,fun t => share c (r t),hr,hr1,hm,ha,ha1,he,
    fun t => combine_nonneg hu (hr t),combine_split h1 hr1,
    fun t => (size_combine hN (r t)).trans (Nat.mul_le_mul_right _ (hm t)),
    fun t => net_group h0 _,fun t => ?_⟩
  exact (cost_group hd n z h0 (hr t)).trans_eq (share_cost c (r t) hp)

end UniqueCFT.Rigidity.Velocity.Circuit
end
