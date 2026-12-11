module

public import NonGaussianQFT.Current.Switch

/-! Source switching with a set of protected edges chosen by inspecting one color. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph

open Classical

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

/-- An inequality only has to hold in the prescribed source sectors. -/
theorem two_mono_of_source {D : Finset V} {p q : Source V}
    {F G : State E → State E → ℝ}
    (h : ∀ n m, g.source n = p → g.source m = q → F n m ≤ G n m) :
    g.two D p q F ≤ g.two D p q G := by
  apply Finset.sum_le_sum
  intro n _
  apply Finset.sum_le_sum
  intro m _
  by_cases hn : g.source n = p
  · by_cases hm : g.source m = q
    · exact mul_le_mul_of_nonneg_left (h n m hn hm)
        (mul_nonneg (g.mass_nonneg D p n) (g.mass_nonneg D q m))
    · simp [mass, hm]
  · simp [mass, hn]

private theorem two_partition_inspection (D : Finset V) (p q : Source V) (x y : V)
    (I : State E → Finset E) (F : State E → State E → ℝ) :
    g.two D p q (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ I n) x y then F n m else 0) =
    ∑ A : Finset E, g.two D p q (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ A) x y then
        (if I n = A then F n m else 0) else 0) := by
  unfold two
  symm
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro m _
  rw [Finset.sum_eq_single (I n)]
  · simp
  · intro A _ h
    simp [Ne.symm h]
  · simp

/-- Switch outside the inspected edges of the first color. The inspection and
the observable must be reproducible from the occupied union and the inspected
entries. This allows a different inspection for each input current. -/
theorem two_switch_inspected (D : Finset V) (p q : Source V) (x y : V)
    (I : State E → Finset E) (F : State E → State E → ℝ)
    (h : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      (∀ e ∈ I n, n e = n' e) → I n = I n' ∧ F n m = F n' m') :
    g.two D p q (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ I n) x y then F n m else 0) =
    g.two D (p + pair x y) (q + pair x y) (fun n m =>
      if g.Linked ((occupied n ∪ occupied m) \ I n) x y then F n m else 0) := by
  rw [g.two_partition_inspection, g.two_partition_inspection]
  apply Finset.sum_congr rfl
  intro A _
  apply g.two_switch D p q A x y (fun n m => if I n = A then F n m else 0)
  intro n m n' m' hu hn _
  by_cases hi : I n = A
  · obtain ⟨hi', hf⟩ := h n m n' m' hu (by rw [hi]; exact hn)
    rw [hi', hf]
  by_cases hi' : I n' = A
  · have he := (h n' m' n m hu.symm (by rw [hi']; exact fun e he => (hn e he).symm)).1
    exact (hi (he.symm.trans hi')).elim
  simp [hi, hi']

end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent.Graph
end
