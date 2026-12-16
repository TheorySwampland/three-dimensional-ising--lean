module

public import UniqueCFT.Lattice.Mixing.Sector
public import UniqueCFT.Lattice.Cluster.MonotoneComparison
import Mathlib.Tactic.Ring

/-!
# Forcing both ends into one sector

In the sector law, the likelihood of containing the two prescribed ends
and aligning each internally is increasing. Positive association therefore
bounds the free crossing by its average under this constraint.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open ConstructiveQFT.Model.Ising3D.ScalingLimit.RandomCurrent

variable {V E E' : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  [Fintype E'] [DecidableEq E']
variable (g : Graph V E) (h : Graph V E') (D L R U W : Finset V)

/-- The relative likelihood of the vertex constraint and both wirings. -/
def wireTilt (S : Finset V) : ℝ :=
  if U ∪ W ⊆ S then fkWiredZ g S (fkWired U W) / g.Z S 0 else 0

lemma wireTilt_nonneg (S : Finset V) : 0 ≤ wireTilt g U W S := by
  unfold wireTilt
  split
  · exact div_nonneg (fkWiredZ_pos g S (fkWired_nonempty U W)).le (g.Z_pos S).le
  · exact le_rfl

lemma wireTilt_mono : Monotone (wireTilt g U W) := by
  intro S T hs
  by_cases hu : U ∪ W ⊆ S
  · rw [wireTilt, wireTilt, ite_eq_left hu, ite_eq_left (hu.trans hs)]
    exact fkWiredZ_mono g (fkWired_xorClosed U W) hs
  · rw [wireTilt, ite_eq_right hu]
    exact wireTilt_nonneg g U W T

/-- Joint sector mass with the first type containing both ends and all
its spins internally aligned on each end. -/
def forcedWeight (S : Finset V) : ℝ :=
  if U ∪ W ⊆ S ∪ L then fkWiredZ g (S ∪ L) (fkWired U W) * h.Z (D \ S ∪ R) 0 else 0

lemma forcedWeight_eq (S : Finset V) :
    forcedWeight g h D L R U W S =
      sectorWeight g h D L R S * wireTilt g U W (S ∪ L) := by
  unfold forcedWeight sectorWeight wireTilt
  split
  · rw [mul_right_comm, mul_div_cancel₀ _ (g.Z_pos _).ne']
  · rw [mul_zero]

lemma forcedWeight_nonneg (S : Finset V) : 0 ≤ forcedWeight g h D L R U W S := by
  rw [forcedWeight_eq]
  exact mul_nonneg (sectorWeight_pos _ _ _ _ _ _).le (wireTilt_nonneg _ _ _ _)

lemma forcedWeight_sum_pos (hs : U ∪ W ⊆ D ∪ L) :
    0 < ∑ S ∈ D.powerset, forcedWeight g h D L R U W S := by
  refine Finset.sum_pos' (fun S _ => forcedWeight_nonneg _ _ _ _ _ _ _ S)
    ⟨D, Finset.mem_powerset.mpr Finset.Subset.rfl, ?_⟩
  rw [forcedWeight, ite_eq_left hs]
  exact mul_pos (fkWiredZ_pos _ _ (fkWired_nonempty U W)) (h.Z_pos _)

/-- Domination of a free crossing by the separately wired crossing in
the tilted sector law. -/
theorem sector_crossing_le (hs : U ∪ W ⊆ D ∪ L) :
    (∑ S ∈ D.powerset, sectorWeight g h D L R S * fkConnection g (S ∪ L) U W) /
      (∑ S ∈ D.powerset, sectorWeight g h D L R S) ≤
    (∑ S ∈ D.powerset, forcedWeight g h D L R U W S * fkWiredConnection g (S ∪ L) U W) /
      (∑ S ∈ D.powerset, forcedWeight g h D L R U W S) := by
  have hn : 0 < ∑ S ∈ D.powerset, sectorWeight g h D L R S :=
    Finset.sum_pos (fun S _ => sectorWeight_pos _ _ _ _ _ S) (Finset.powerset_nonempty D)
  apply (div_le_div_iff₀ hn (forcedWeight_sum_pos g h D L R U W hs)).mpr
  have hpos := sector_positive g h D L R (fun S => fkConnection g (S ∪ L) U W)
    (fun S => wireTilt g U W (S ∪ L)) (fun _ => fkConnection_nonneg _ _ _ _)
    (fun _ => wireTilt_nonneg _ _ _ _)
    (fun _ _ hST => fkConnection_mono _ (Finset.union_subset_union_left hST) _ _)
    (fun _ _ hST => wireTilt_mono _ _ _ (Finset.union_subset_union_left hST))
  simp only [forcedWeight_eq]
  apply hpos.trans
  rw [mul_comm _ (∑ S ∈ D.powerset, sectorWeight g h D L R S)]
  apply mul_le_mul_of_nonneg_left _ hn.le
  refine Finset.sum_le_sum fun S _ => ?_
  rw [mul_comm (fkConnection _ _ _ _), ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (fkConnection_le_wired g (S ∪ L) U W)
    (mul_nonneg (sectorWeight_pos _ _ _ _ _ _).le (wireTilt_nonneg _ _ _ _))

end UniqueCFT.Mixing

end
