module

public import UniqueCFT.Lattice.Mixing.Bond
import IsingI.PositiveCurrent.Zero
import Mathlib.Tactic.Ring

/-!
# Joint expansion of spins and bonds

The identities hold before dividing by a partition function, allowing
arbitrary constraints or observables to be inserted on the spin side.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

private lemma edge_split (t : ℝ) (a b : Bool) :
    Real.exp (t * DSS.sgn a * DSS.sgn b) =
      (if a = b then 2 * Real.sinh t else 0) + Real.exp (-t) := by
  cases a <;> cases b <;> simp [DSS.sgn, Real.sinh_eq] <;> ring

omit [Fintype V] in
lemma fkBond_eq (D : Finset V) {B : Finset E} (hB : B ⊆ g.edges D) :
    fkBond g D B =
      (∏ e ∈ B, 2 * Real.sinh (g.coupling e)) *
      ∏ e ∈ g.edges D \ B, Real.exp (-g.coupling e) := by
  unfold fkBond
  rw [← Finset.prod_sdiff hB, mul_comm]
  congr 1
  · exact Finset.prod_congr rfl fun e he => by simp [he]
  · exact Finset.prod_congr rfl fun e he => by simp [(Finset.mem_sdiff.mp he).2]

omit [Fintype V] in
lemma fieldWeight_eq_sum_fkBond (D : Finset V) (σ : V → Bool) :
    g.fieldWeight D 0 1 0 σ =
      ∑ B ∈ (g.edges D).powerset, if fkAligned g B σ then fkBond g D B else 0 := by
  simp only [Graph.fieldWeight, one_mul, zero_mul, add_zero, Real.exp_sum, edge_split]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun B hB => ?_
  rw [Finset.prod_ite_zero, fkBond_eq g D (Finset.mem_powerset.mp hB)]
  by_cases h : fkAligned g B σ
  · have h' : ∀ e ∈ B, σ (g.left e) = σ (g.right e) := h
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : ¬∀ e ∈ B, σ (g.left e) = σ (g.right e) := h
    rw [ite_eq_right h, ite_eq_right h', zero_mul]

/-- Edwards–Sokal expansion with a spin test, in fair-spin normalization. -/
lemma fkExpansion (D : Finset V) (F : (V → Bool) → ℝ) :
    Graph.spinAvg (fun σ => g.fieldWeight D 0 1 0 σ * F σ) =
      ∑ B ∈ (g.edges D).powerset, fkBond g D B *
        Graph.spinAvg (fun σ => if fkAligned g B σ then F σ else 0) := by
  simp only [Graph.spinAvg, fieldWeight_eq_sum_fkBond, div_eq_mul_inv,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun B _ => Finset.sum_congr rfl fun σ _ => ?_
  by_cases h : fkAligned g B σ <;> simp [h, mul_assoc]

/-- The free bond law and the vacuum current law have the same normalizer. -/
lemma fkMass_sum (D : Finset V) :
    ∑ B ∈ (g.edges D).powerset, fkMass g D B = g.Z D 0 := by
  simpa only [mul_one, Graph.zeroPartition, fkMass] using
    (fkExpansion g D (fun _ => 1)).symm

lemma fkConnection_le_one (D U W : Finset V) : fkConnection g D U W ≤ 1 := by
  apply (div_le_iff₀ (g.Z_pos D)).mpr
  rw [one_mul, ← fkMass_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  split
  · exact le_rfl
  · exact fkMass_nonneg g D B

end UniqueCFT.Mixing

end
