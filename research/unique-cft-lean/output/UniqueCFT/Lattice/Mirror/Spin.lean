module

public import UniqueCFT.Lattice.Mirror.Doubled

/-! Counting the spin configurations on a site reflection.
An agreement set records the relative spin on each two-point orbit.
The fixed points carry one free spin each. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (M : FoldedGraph V E)

/-- Reconstruct a spin configuration from the agreement sites and the
spins on the closed positive side. -/
def assemble (S : Finset V) (σ : V → Bool) (x : V) : Bool :=
  if M.flip x ∈ M.side then
    if M.flip x ∈ S then σ (M.flip x) else !(σ (M.flip x))
  else σ x

theorem front_flip_notMem {x : V} (hx : x ∈ M.front) : M.flip x ∉ M.side := by
  rcases Finset.mem_union.mp hx with hs | hp
  · exact M.opposite _ hs
  · rw [M.fixed x hp]
    exact Finset.disjoint_right.mp M.disjoint hp

theorem assemble_front (S : Finset V) (σ : V → Bool) {x : V} (hx : x ∈ M.front) :
    assemble M S σ x = σ x := by
  simp only [assemble, ite_eq_right (front_flip_notMem M hx)]

theorem assemble_flip (S : Finset V) (σ : V → Bool) {x : V} (hx : x ∈ M.side) :
    assemble M S σ (M.flip x) = if x ∈ S then σ x else !(σ x) := by
  simp only [assemble, M.invol, ite_eq_left hx]

/-- Exchange selected spins between two independent uniform configurations. -/
theorem spinAvg_exchange (e : V ≃ V) (D : Finset V) (F : (V → Bool) → ℝ) :
    spinAvg F = spinAvg (fun σ => spinAvg (fun τ =>
      F (fun x => if e x ∈ D then τ (e x) else σ x))) := by
  let swap (s : (V → Bool) × (V → Bool)) :=
    ((fun x => if e x ∈ D then s.2 (e x) else s.1 x),
     (fun y => if y ∈ D then s.1 (e.symm y) else s.2 y))
  have hs : Function.Involutive swap := by
    intro s
    apply Prod.ext
    · funext x
      by_cases hx : e x ∈ D <;> simp [swap, hx]
    · funext y
      by_cases hy : y ∈ D <;> simp [swap, hy]
  have hsum : (∑ s : (V → Bool) × (V → Bool), F s.1) =
      ∑ s : (V → Bool) × (V → Bool), F (swap s).1 :=
    (Equiv.sum_comp (hs.toPerm swap) (fun s => F s.1)).symm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← Finset.mul_sum] at hsum
  simp only [spinAvg, div_eq_mul_inv, ← Finset.sum_mul]
  dsimp only [swap] at hsum
  rw [← hsum]
  field_simp

/-- Agreement sites of two replicas in a finite domain. -/
def matching (σ τ : V → Bool) (D : Finset V) : Finset V :=
  D.filter fun v => σ v = τ v

/-- Each pattern of agreement with a fixed configuration has the same
number of preimages under the uniform spin law. -/
theorem matching_sum (σ : V → Bool) (D : Finset V) (F : Finset V → ℝ) :
    (∑ S ∈ D.powerset, F S) =
      2 ^ D.card * spinAvg (fun τ => F (matching σ τ D)) := by
  induction D using Finset.induction_on generalizing F with
  | empty => simp [spinAvg, matching]
  | @insert x D hx ih =>
    let toggle (τ : V → Bool) := Function.update τ x (!τ x)
    have hi : Function.Involutive toggle := by intro τ; simp [toggle]
    have he (τ : V → Bool) :
        F (matching σ τ D) + F (insert x (matching σ τ D)) =
        F (matching σ τ (insert x D)) + F (matching σ (toggle τ) (insert x D)) := by
      have hm : matching σ (toggle τ) D = matching σ τ D := by
        apply Finset.filter_congr
        intro y hy
        have h : y ≠ x := fun e => hx (e ▸ hy)
        simp [toggle, Function.update_of_ne h]
      have eq (ρ : V → Bool) : matching σ ρ (insert x D) =
          if σ x = ρ x then insert x (matching σ ρ D) else matching σ ρ D :=
        Finset.filter_insert _ _ _
      rw [eq, eq, hm, show toggle τ x = !τ x by simp [toggle]]
      cases σ x <;> cases τ x <;> simp [add_comm]
    have hsum := Equiv.sum_comp (hi.toPerm toggle) (fun τ => F (matching σ τ (insert x D)))
    change (∑ τ, F (matching σ (toggle τ) (insert x D))) = _ at hsum
    rw [Finset.sum_powerset_insert hx, ih F, ih (fun S => F (insert x S)), ← mul_add,
      Finset.card_insert_of_notMem hx, pow_succ, mul_assoc]
    simp only [spinAvg, ← add_div, ← Finset.sum_add_distrib, he]
    rw [Finset.sum_add_distrib, hsum]
    ring

/-- Sum over all choices of the agreement set. The factor on the
right counts exactly the two-point reflection orbits. -/
theorem assemble_sum (F : (V → Bool) → ℝ) :
    (∑ S ∈ M.side.powerset, spinAvg (fun σ => F (assemble M S σ))) =
      2 ^ M.side.card * spinAvg F := by
  rw [spinAvg_exchange M.flip M.side F]
  have he (σ τ : V → Bool) :
      assemble M (matching σ τ M.side) σ =
        fun x => if M.flip x ∈ M.side then τ (M.flip x) else σ x := by
    funext x
    by_cases hx : M.flip x ∈ M.side
    · simp only [assemble, matching, Finset.mem_filter, hx, true_and, ite_true]
      cases σ (M.flip x) <;> cases τ (M.flip x) <;> rfl
    · simp [assemble, hx]
  have hσ (σ : V → Bool) : (∑ S ∈ M.side.powerset, F (assemble M S σ)) =
      2 ^ M.side.card * spinAvg (fun τ =>
        F (fun x => if M.flip x ∈ M.side then τ (M.flip x) else σ x)) := by
    rw [matching_sum σ]
    simp_rw [he]
  have ha {ι : Type} (S : Finset ι) (f : ι → (V → Bool) → ℝ) :
      (∑ i ∈ S, spinAvg (f i)) = spinAvg (fun σ => ∑ i ∈ S, f i σ) := by
    simp only [spinAvg, div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_comm]
  rw [ha M.side.powerset (fun S σ => F (assemble M S σ))]
  simp_rw [hσ]
  simp only [spinAvg, ← Finset.mul_sum, mul_div_assoc]

end UniqueCFT.Mirror
end
