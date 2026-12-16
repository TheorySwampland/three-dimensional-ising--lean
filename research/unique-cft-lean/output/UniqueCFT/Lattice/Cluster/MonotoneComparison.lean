module

public import UniqueCFT.Lattice.Cluster.Monotone
public import UniqueCFT.Lattice.Cluster.MonotonePair

/-!
# Comparison with the wired Ising pair

The connection probability in the wired bond law equals a spin pair
conditioned on the two wiring events. Summing the Edwards–Sokal formula
over all bonds gives the numerator before taking any ratio.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E)

lemma fkWiredMass_pair_sum (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    (∑ B ∈ (g.edges D).powerset, if fkConnects g U W B then
      fkWiredMass g D (fkWired U W) B else 0) =
    Graph.spinAvg (fun σ => g.fieldWeight D 0 1 0 σ *
      (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) := by
  rw [fkExpansion]
  exact Finset.sum_congr rfl fun B _ => fkWiredMass_pair g D hx hy B

/-- Edwards–Sokal identity conditioned on independent wiring at each end. -/
lemma fkWiredConnection_eq_wiredPair (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    fkWiredConnection g D U W =
      (Graph.spinAvg fun σ => g.fieldWeight D 0 1 0 σ *
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) /
      fkWiredZ g D (fkWired U W) := by
  rw [fkWiredConnection, fkWiredMass_pair_sum g D hx hy]

/-- A free connection is bounded by the spin pair under separate wiring. -/
lemma fkConnection_le_wiredPair (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    fkConnection g D U W ≤
      (Graph.spinAvg fun σ => g.fieldWeight D 0 1 0 σ *
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) /
      fkWiredZ g D (fkWired U W) :=
  (fkConnection_le_wired g D U W).trans_eq (fkWiredConnection_eq_wiredPair g D hx hy)

/-- Cross-multiplied comparison for replica sums. -/
lemma fkConnection_mul_wiredZ_le (D : Finset V) {U W : Finset V} {x y : V}
    (hx : x ∈ U) (hy : y ∈ W) :
    fkConnection g D U W * fkWiredZ g D (fkWired U W) ≤
      Graph.spinAvg (fun σ => g.fieldWeight D 0 1 0 σ *
        (if fkWired U W σ then DSS.sgn (σ x) * DSS.sgn (σ y) else 0)) :=
  (le_div_iff₀ (fkWiredZ_pos g D (fkWired_nonempty U W))).mp
    (fkConnection_le_wiredPair g D hx hy)

lemma fkWiredConnection_nonneg (D U W : Finset V) : 0 ≤ fkWiredConnection g D U W :=
  (fkConnection_nonneg g D U W).trans (fkConnection_le_wired g D U W)

lemma fkWiredConnection_le_one (D U W : Finset V) : fkWiredConnection g D U W ≤ 1 := by
  apply (div_le_iff₀ (fkWiredZ_pos g D (fkWired_nonempty U W))).mpr
  rw [one_mul, ← fkWiredMass_sum]
  refine Finset.sum_le_sum fun B _ => ?_
  split
  · exact le_rfl
  · exact fkWiredMass_nonneg g D _ B

end UniqueCFT.Mixing

end
