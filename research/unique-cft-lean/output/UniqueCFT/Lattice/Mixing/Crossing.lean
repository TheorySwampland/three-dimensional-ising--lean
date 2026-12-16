module

public import UniqueCFT.Lattice.Mixing.Force
public import UniqueCFT.Lattice.Mixing.ReplicaTest
public import UniqueCFT.Lattice.Mirror.Buffer
public import UniqueCFT.Lattice.Wiring.Connection
import Mathlib.Tactic.Ring

/-!
# Two-replica crossings versus a single wired correlation

Requiring all terminal spins to belong to the agreement type and wiring the
two ends increases its chance of crossing. The constrained spin pair is the
bias of the squared equal- and opposite-orientation weights.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph
open UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (D : Finset V) {U W : Finset V}

lemma replicaCross_eq (U W : Finset V) :
    replicaCross g D U W =
      (∑ S ∈ D.powerset, sectorWeight (doubled g) (doubled g) D ∅ ∅ S *
        fkConnection (doubled g) S U W) /
      (∑ S ∈ D.powerset, sectorWeight (doubled g) (doubled g) D ∅ ∅ S) := by
  dsimp only [replicaCross]
  rw [conv_comm (partition _) (crossingMass _ _ _)]
  simp only [conv, sectorWeight, Finset.union_empty, crossingMass, partition]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm _ _ _

lemma forced_sum (hs : U ∪ W ⊆ D) :
    (∑ S ∈ D.powerset, forcedWeight (doubled g) (doubled g) D ∅ ∅ U W S) =
      2 ^ D.card * replicaWiredTest g D U W (fun _ => 1) := by
  simpa only [forcedWeight, Finset.union_empty, fkWiredZ] using
    replicaWiredTest_expansion g D hs (fun _ => 1) (fun _ _ _ => rfl)

lemma forced_pair_sum {x y : V} (hx : x ∈ U) (hy : y ∈ W) (hs : U ∪ W ⊆ D) :
    (∑ S ∈ D.powerset, forcedWeight (doubled g) (doubled g) D ∅ ∅ U W S *
      fkWiredConnection (doubled g) S U W) =
      2 ^ D.card * replicaWiredTest g D U W (fun σ => DSS.sgn (σ x) * DSS.sgn (σ y)) := by
  rw [← replicaWiredTest_expansion g D hs _ (fun σ τ h => by
    rw [h x (Finset.mem_union_left _ hx), h y (Finset.mem_union_right _ hy)])]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [forcedWeight, Finset.union_empty]
  split
  · rw [fkWiredConnection_eq_wiredPair (doubled g) S hx hy, mul_right_comm,
      mul_div_cancel₀ _ (fkWiredZ_pos _ _ (fkWired_nonempty U W)).ne']
  · rw [zero_mul]

/-- No separation or geometry is needed for this finite-graph comparison. -/
theorem replicaCross_le_wired (hU : U.Nonempty) (hW : W.Nonempty) (hs : U ∪ W ⊆ D) :
    replicaCross g D U W ≤
      2 * fkWiredConnection g D U W / (1 + fkWiredConnection g D U W ^ 2) := by
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hW
  have h := sector_crossing_le (doubled g) (doubled g) D ∅ ∅ U W (by simpa using hs)
  simp only [Finset.union_empty] at h
  rw [replicaCross_eq]
  refine h.trans_eq ?_
  rw [forced_sum g D hs, forced_pair_sum g D hx hy hs,
    mul_div_mul_left _ _ (by positivity : (2 : ℝ) ^ D.card ≠ 0)]
  exact replicaWiredPair g D hx hy

/-- Bound in the strong-field wiring convention for the original graph. -/
theorem replicaCross_le_correlation (hU : U.Nonempty) (hW : W.Nonempty) (hs : U ∪ W ⊆ D) :
    replicaCross g D U W ≤
      2 * Wiring.wiredCorrelation (Wiring.couplingOn g D) U W /
        (1 + Wiring.wiredCorrelation (Wiring.couplingOn g D) U W ^ 2) := by
  have h := replicaCross_le_wired g D hU hW hs
  obtain ⟨x, hx⟩ := hU
  obtain ⟨y, hy⟩ := hW
  rwa [Wiring.fkWiredConnection_eq_wiredCorrelation g D hx hy] at h

end UniqueCFT.Mixing

end
