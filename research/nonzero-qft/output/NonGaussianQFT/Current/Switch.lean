module

public import NonGaussianQFT.Current.SwitchEdge

/-! Switching finite random currents on a fixed edge set or along a connection
selected from the occupied union away from protected edges. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- Switch both sources by the boundary of a fixed set of edges. Wherever the
observable contributes, every switched edge must belong to the occupied union.
The observable may also use both individual states on any untouched edges. -/
theorem two_switch_fixed (D : Finset V) (p q : Source V) (A : Finset E) (c : E → ZMod 2)
    (F : State E → State E → ℝ)
    (hF : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      (∀ e ∈ A, n e = n' e) → (∀ e ∈ A, m e = m' e) → F n m = F n' m')
    (hA : ∀ e ∈ A, c e = 0)
    (hs : ∀ n m, F n m ≠ 0 → ∀ e ∉ occupied n ∪ occupied m, c e = 0) :
    g.two D p q F =
      g.two D (p + Current.boundary g.left g.right c) (q + Current.boundary g.left g.right c) F := by
  have hz : Current.boundary g.left g.right 0 = 0 := by
    funext v
    simp [Current.boundary]
  have hstep (s : Finset E) :
      g.two D p q F =
        g.two D (p + Current.boundary g.left g.right (∑ e ∈ s, Pi.single e (c e)))
          (q + Current.boundary g.left g.right (∑ e ∈ s, Pi.single e (c e))) F := by
    induction s using Finset.induction_on with
    | empty => simp [hz]
    | @insert e s he ih =>
      rw [Finset.sum_insert he, add_comm (Pi.single e (c e) : E → ZMod 2), Current.boundary_add,
        ← add_assoc, ← add_assoc]
      refine ih.trans ?_
      by_cases hce : c e = 0
      · simp [hce, hz]
      have hone : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
      rw [hone _ hce]
      apply g.two_switch_edge D _ _ A e F hF (fun ha => hce (hA e ha))
      intro n m hm
      by_contra h
      exact hce (hs n m h e hm)
  simpa only [Finset.univ_sum_single] using hstep Finset.univ

/-- Partition a pair of currents by the exact occupied union before choosing a
switching witness. This keeps the witness independent of the two colorings. -/
private theorem two_partition_union (D : Finset V) (p q : Source V)
    (F : State E → State E → ℝ) (P : Finset E → Prop) :
    g.two D p q (fun n m => if P (occupied n ∪ occupied m) then F n m else 0) =
      ∑ U : Finset E with P U,
        g.two D p q (fun n m => if occupied n ∪ occupied m = U then F n m else 0) := by
  unfold two
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [← Finset.mul_sum, Finset.sum_ite_eq]
  simp

/-- The random-current switching lemma on the connection event outside `A`.
The observable may inspect the full occupied union and both individual currents
on the protected edges in `A`. Equal endpoints are allowed. -/
theorem two_switch (D : Finset V) (p q : Source V) (A : Finset E) (x y : V)
    (F : State E → State E → ℝ)
    (hF : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      (∀ e ∈ A, n e = n' e) → (∀ e ∈ A, m e = m' e) → F n m = F n' m') :
    g.two D p q (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ A) x y then F n m else 0) =
    g.two D (p + pair x y) (q + pair x y) (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ A) x y then F n m else 0) := by
  let P := fun U : Finset E => g.Linked (U \ A) x y
  rw [g.two_partition_union D p q F P, g.two_partition_union D (p + pair x y) (q + pair x y) F P]
  apply Finset.sum_congr rfl
  intro U hU
  obtain ⟨c, hc, hb⟩ := (Finset.mem_filter.mp hU).2
  rw [← hb]
  apply g.two_switch_fixed D p q A c
  · intro n m n' m' hu hn hm
    rw [hu, hF n m n' m' hu hn hm]
  · intro e he
    exact hc e (fun h => (Finset.mem_sdiff.mp h).2 he)
  · intro n m hnm e he
    have hu : occupied n ∪ occupied m = U := by
      by_contra h
      exact hnm (ite_eq_right h)
    exact hc e (fun h => he (hu.symm ▸ (Finset.mem_sdiff.mp h).1))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
