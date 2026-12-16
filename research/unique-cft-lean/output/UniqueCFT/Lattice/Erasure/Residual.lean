module

public import UniqueCFT.Lattice.Mixing.Force
public import UniqueCFT.Lattice.Mirror.Doubled
public import UniqueCFT.Lattice.Wiring.Connection

/-!
# Residual sectors after removing the signed boundary components

S denotes the original disagreement sites. After flipping the second
copy they are the agreement sites of the residual two-layer graph.
The interaction k penalizes membership of the opposite sector.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Erasure

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent
open UniqueCFT.Mixing UniqueCFT.Mirror

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
variable (g : Graph V E) (D : Finset V) (k : V → ℝ)

/-- Unnormalized weight on the residual disagreement set. -/
def residual (S : Finset V) : ℝ :=
  Real.exp (-2 * ∑ v ∈ D \ S, k v) * (doubled g).Z S 0 * (doubled g).Z (D \ S) 0

/-- Unnormalized probability of reaching J from x in the residual sector. -/
def residualSum (x : V) (J : Finset V) : ℝ :=
  ∑ S ∈ D.powerset, residual g D k S *
    (if x ∈ S then fkConnection (doubled g) S {x} J else 0)

/-- Restrict J to the indicated sector and wire J internally. -/
def pinnedResidual (J S : Finset V) : ℝ :=
  if J ⊆ S then Real.exp (-2 * ∑ v ∈ D \ S, k v) *
    fkWiredZ (doubled g) S (fkWired ∅ J) * (doubled g).Z (D \ S) 0 else 0

/-- Unnormalized connection under the extra wiring. -/
def pinnedSum (x : V) (J : Finset V) : ℝ :=
  ∑ S ∈ D.powerset, pinnedResidual g D k J S *
    (if x ∈ S then fkWiredConnection (doubled g) S {x} J else 0)

theorem residual_pos (S : Finset V) : 0 < residual g D k S :=
  mul_pos (mul_pos (Real.exp_pos _) ((doubled g).Z_pos _)) ((doubled g).Z_pos _)

theorem residual_sum_pos : 0 < ∑ S ∈ D.powerset, residual g D k S :=
  Finset.sum_pos (fun S _ => residual_pos g D k S) (Finset.powerset_nonempty D)

theorem residualSum_nonneg (x : V) (J : Finset V) : 0 ≤ residualSum g D k x J := by
  refine Finset.sum_nonneg fun S _ => mul_nonneg (residual_pos g D k S).le ?_
  split
  · exact fkConnection_nonneg _ _ _ _
  · exact le_rfl

theorem pinnedResidual_nonneg (J S : Finset V) : 0 ≤ pinnedResidual g D k J S := by
  unfold pinnedResidual
  split
  · exact (mul_pos (mul_pos (Real.exp_pos _) (fkWiredZ_pos _ _ (fkWired_nonempty _ _)))
      ((doubled g).Z_pos _)).le
  · exact le_rfl

theorem pinnedResidual_sum_pos {J : Finset V} (hj : J ⊆ D) :
    0 < ∑ S ∈ D.powerset, pinnedResidual g D k J S := by
  refine Finset.sum_pos' (fun S _ => pinnedResidual_nonneg g D k J S)
    ⟨D, Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
  rw [pinnedResidual, ite_eq_left hj]
  exact mul_pos (mul_pos (Real.exp_pos _) (fkWiredZ_pos _ _ (fkWired_nonempty _ _)))
    ((doubled g).Z_pos _)

end UniqueCFT.Erasure

end
