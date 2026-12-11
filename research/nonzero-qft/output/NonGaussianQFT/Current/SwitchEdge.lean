module

public import NonGaussianQFT.Current.Basic

/-! A one-edge switching identity for finite currents with three edge states. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

open Classical Function

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

/-- With at least one occupied edge copy, summing the two local weights at
fixed parities is unchanged by toggling both parities. In the even-even
class the three allowed terms have total weight `cosh² t - 1 = sinh² t`. -/
private theorem edgeWeight_switch (t : ℝ) (H : ZMod 2 → ZMod 2 → ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, edgeWeight t i * edgeWeight t j *
      (if i = 0 ∧ j = 0 then 0 else H (i.val : ZMod 2) j.val)) =
    ∑ i : Fin 3, ∑ j : Fin 3, edgeWeight t i * edgeWeight t j *
      (if i = 0 ∧ j = 0 then 0 else H ((i.val : ZMod 2) + 1) ((j.val : ZMod 2) + 1)) := by
  simp [Fin.sum_univ_three, edgeWeight, CharTwo.two_eq_zero, CharTwo.add_self_eq_zero]
  linear_combination (H 0 0 - H 1 1) * Real.cosh_sq_sub_sinh_sq t

/-- Split off one distinguished coordinate in a finite sum over edge states. -/
private theorem sum_state_split (e : E) (f : State E → ℝ) :
    (∑ n, f n) = ∑ s : State {d : E // d ≠ e}, ∑ i : Fin 3,
      f (update ((Equiv.funSplitAt e (Fin 3)).symm (0, s)) e i) := by
  rw [← (Equiv.funSplitAt e (Fin 3)).symm.sum_comp f, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => congrArg f ?_
  funext d
  by_cases hd : d = e
  · subst d
    simp
  · simp [hd]

private theorem sum_two_split (e : E) (f : State E → State E → ℝ) :
    (∑ n, ∑ m, f n m) =
      ∑ s : State {d : E // d ≠ e}, ∑ t : State {d : E // d ≠ e},
        ∑ i : Fin 3, ∑ j : Fin 3,
          f (update ((Equiv.funSplitAt e (Fin 3)).symm (0, s)) e i)
            (update ((Equiv.funSplitAt e (Fin 3)).symm (0, t)) e j) := by
  rw [sum_state_split e]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm, sum_state_split e]
  apply Finset.sum_congr rfl
  intro t _
  rw [Finset.sum_comm]

namespace Graph

variable (g : Graph V E)

omit [Fintype V] [DecidableEq V] in
private theorem prod_weight_update (n : State E) (e : E) (i : Fin 3) :
    (∏ d, edgeWeight (g.coupling d) (update n e i d)) =
      edgeWeight (g.coupling e) i *
        ∏ d ∈ Finset.univ.erase e, edgeWeight (g.coupling d) (n d) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e), update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro d hd
  rw [update_of_ne (Finset.mem_erase.mp hd).1]

omit [Fintype V] in
private theorem occupied_union_update (n m : State E) (e : E) {i j : Fin 3}
    (h : ¬ (i = 0 ∧ j = 0)) :
    occupied (update n e i) ∪ occupied (update m e j) =
      occupied (update n e 1) ∪ occupied (update m e 1) := by
  ext d
  by_cases hd : d = e
  · subst d
    simp only [Finset.mem_union, mem_occupied, update_self]
    tauto
  · simp [hd]

omit [Fintype V] in
private theorem source_update_iff (p : Source V) (n : State E) (e : E)
    (i : Fin 3) (a : ZMod 2) :
    g.source (update n e i) = p + Current.boundary g.left g.right (Pi.single e a) ↔
      Current.boundary g.left g.right (update (parity n) e ((i.val : ZMod 2) + a)) = p := by
  have he : update (parity n) e ((i.val : ZMod 2) + a) =
      parity (update n e i) + Pi.single e a := by
    funext d
    by_cases hd : d = e
    · subst d
      simp [parity]
    · simp [hd, parity]
  rw [he, Current.boundary_add]
  let b := Current.boundary g.left g.right (Pi.single e a)
  have hc (s : Source V) : s + b + b = s := by
    funext v
    exact CharTwo.add_cancel_right _ _
  change g.source (update n e i) = p + b ↔ g.source (update n e i) + b = p
  constructor
  · intro h
    rw [h, hc]
  · intro h
    rw [← h, hc]

private theorem mass_pair (D : Finset V) (p q : Source V) (n m : State E) (z : ℝ) :
    g.mass D p n * g.mass D q m * z =
      if g.source n = p ∧ g.source m = q ∧ occupied n ∪ occupied m ⊆ g.edges D then
        (∏ d, edgeWeight (g.coupling d) (n d)) *
          (∏ d, edgeWeight (g.coupling d) (m d)) * z
      else 0 := by
  simp only [mass, weight, Finset.union_subset_iff]
  split_ifs <;> simp_all

/-- The factors left after removing the local weights at an occupied edge.
Only the two boundary tests depend on its parities. -/
private def edgeTest (D : Finset V) (p q : Source V) (e : E)
    (F : State E → State E → ℝ) (n m : State E) (a b : ZMod 2) : ℝ :=
  if Current.boundary g.left g.right (update (parity n) e a) = p ∧
      Current.boundary g.left g.right (update (parity m) e b) = q ∧
      occupied (update n e 1) ∪ occupied (update m e 1) ⊆ g.edges D then
    (∏ d ∈ Finset.univ.erase e, edgeWeight (g.coupling d) (n d)) *
      (∏ d ∈ Finset.univ.erase e, edgeWeight (g.coupling d) (m d)) *
      F (update n e 1) (update m e 1)
  else 0

private theorem mass_pair_update (D : Finset V) (p q : Source V) (A : Finset E)
    (e : E) (F : State E → State E → ℝ)
    (hF : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      (∀ d ∈ A, n d = n' d) → (∀ d ∈ A, m d = m' d) → F n m = F n' m')
    (he : e ∉ A) (hs : ∀ n m, e ∉ occupied n ∪ occupied m → F n m = 0)
    (n m : State E) (a : ZMod 2) (i j : Fin 3) :
    g.mass D (p + Current.boundary g.left g.right (Pi.single e a)) (update n e i) *
      g.mass D (q + Current.boundary g.left g.right (Pi.single e a)) (update m e j) *
      F (update n e i) (update m e j) =
    edgeWeight (g.coupling e) i * edgeWeight (g.coupling e) j *
      (if i = 0 ∧ j = 0 then 0 else
        g.edgeTest D p q e F n m ((i.val : ZMod 2) + a) ((j.val : ZMod 2) + a)) := by
  by_cases hij : i = 0 ∧ j = 0
  · rw [ite_eq_left hij, hs _ _ (by simp [hij.1, hij.2]), mul_zero, mul_zero]
  have hu := occupied_union_update n m e hij
  have hfix (s : State E) (k : Fin 3) (d : E) (hd : d ∈ A) :
      update s e k d = update s e 1 d := by
    have h : d ≠ e := by rintro rfl; exact he hd
    simp [h]
  rw [ite_eq_right hij, hF _ _ _ _ hu (hfix n i) (hfix m j), mass_pair, hu]
  simp only [g.source_update_iff, edgeTest]
  split
  · rw [g.prod_weight_update, g.prod_weight_update]
    ring
  · rw [mul_zero]

/-- Toggle both source sets along one edge of the occupied union. The
observable can inspect the individual currents on protected edges `A`. -/
theorem two_switch_edge (D : Finset V) (p q : Source V) (A : Finset E) (e : E)
    (F : State E → State E → ℝ)
    (hF : ∀ n m n' m', occupied n ∪ occupied m = occupied n' ∪ occupied m' →
      (∀ d ∈ A, n d = n' d) → (∀ d ∈ A, m d = m' d) → F n m = F n' m')
    (he : e ∉ A) (hs : ∀ n m, e ∉ occupied n ∪ occupied m → F n m = 0) :
    g.two D p q F =
      g.two D (p + Current.boundary g.left g.right (Pi.single e 1))
        (q + Current.boundary g.left g.right (Pi.single e 1)) F := by
  have hz : Current.boundary g.left g.right (Pi.single e 0) = 0 := by
    funext v
    simp [Current.boundary]
  have hlocal (n m : State E) :
      (∑ i : Fin 3, ∑ j : Fin 3, g.mass D p (update n e i) * g.mass D q (update m e j) *
        F (update n e i) (update m e j)) =
      ∑ i : Fin 3, ∑ j : Fin 3,
        g.mass D (p + Current.boundary g.left g.right (Pi.single e 1)) (update n e i) *
          g.mass D (q + Current.boundary g.left g.right (Pi.single e 1)) (update m e j) *
          F (update n e i) (update m e j) := by
    have h := g.mass_pair_update D p q A e F hF he hs n m
    have hzero := h 0
    simp only [hz, add_zero] at hzero
    simp_rw [hzero, h 1]
    exact edgeWeight_switch _ _
  unfold two
  rw [sum_two_split e, sum_two_split e (fun n m =>
    g.mass D (p + Current.boundary g.left g.right (Pi.single e 1)) n *
      g.mass D (q + Current.boundary g.left g.right (Pi.single e 1)) m * F n m)]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => hlocal _ _

end Graph
end ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
end
