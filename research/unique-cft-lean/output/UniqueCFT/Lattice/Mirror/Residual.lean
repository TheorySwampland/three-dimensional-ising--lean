module

public import UniqueCFT.Lattice.Mirror.Action
public import UniqueCFT.Lattice.Mirror.Exposure

/-! The reflected difference is the average of the original-coupling
correlation on the unexposed graph. The exposure uses just one vacuum
current in the doubled agreement sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open RandomCurrent RandomCurrent.Graph

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]

variable (M : FoldedGraph V E)

/-- Total mass of the folded spin law, summed over the agreement sites. -/
def sectorMass : ℝ :=
  conv (fun S => partition (doubled M.half) (S ∪ M.plane))
    (partition (doubled M.half)) M.side

/-- Weight of the exposed set outside the mirror. The sum in the
second factor is the ordinary agreement law of two free replicas on
the unexposed graph. -/
def residualMass (A : Finset V) : ℝ :=
  let g := doubled M.half
  markedMass g M.plane A * conv (partition g) (partition g) (M.side \ A)

theorem sectorMass_pos : 0 < sectorMass M :=
  Finset.sum_pos (fun _ _ => mul_pos (Graph.Z_pos _ _) (Graph.Z_pos _ _))
    (Finset.powerset_nonempty M.side)

theorem residualMass_nonneg (A : Finset V) : 0 ≤ residualMass M A :=
  mul_nonneg (markedMass_nonneg _ _ _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (Graph.Z_nonneg _ _ _) (Graph.Z_nonneg _ _ _))

theorem residualMass_sum : (∑ A ∈ M.side.powerset, residualMass M A) = sectorMass M :=
  (partition_conv (doubled M.half) M.disjoint _).symm

theorem spinAvg_const_mul (a : ℝ) (F : (V → Bool) → ℝ) :
    spinAvg (fun σ => a * F σ) = a * spinAvg F := by
  rw [spinAvg, spinAvg, ← Finset.mul_sum, mul_div_assoc]

theorem spinAvg_mul_const (F : (V → Bool) → ℝ) (a : ℝ) :
    spinAvg (fun σ => F σ * a) = spinAvg F * a := by
  rw [spinAvg, spinAvg, ← Finset.sum_mul, div_mul_eq_mul_div]

theorem sectorMass_eq (hm : Splits M) :
    sectorMass M = 2 ^ M.side.card * M.vacuum := by
  simpa only [mul_one, spinAvg_const_mul, spinAvg_mul_const, spinAvg_weight,
    sectorMass, conv, partition, FoldedGraph.vacuum] using sector_expansion M hm (fun _ => 1)

theorem restore_side (S : Finset V) (σ τ : V → Bool) {i : V} (hi : i ∈ M.side) :
    restore M S σ τ i = if i ∈ S then σ i else τ i := by
  rw [restore, assemble_front M S _ (Finset.mem_union_left _ hi)]
  by_cases h : i ∈ S <;> simp [hi, h]

theorem restore_flip (S : Finset V) (σ τ : V → Bool) {i : V} (hi : i ∈ M.side) :
    restore M S σ τ (M.flip i) = if i ∈ S then σ i else !(τ i) := by
  rw [restore, assemble_flip M S _ hi]
  by_cases h : i ∈ S <;> simp [hi, h]

private def pairDifference (i j : V) (σ : V → Bool) :=
  DSS.sgn (σ i) * DSS.sgn (σ j) - DSS.sgn (σ i) * DSS.sgn (σ (M.flip j))

private theorem spinAvg_difference (i j : V) :
    spinAvg (fun σ => weight M.full Finset.univ σ * pairDifference M i j σ) =
      M.vacuum * (M.pairValue i j - M.pairValue i (M.flip j)) := by
  have hsub (F G : (V → Bool) → ℝ) :
      spinAvg (fun σ => F σ - G σ) = spinAvg F - spinAvg G := by
    simp only [spinAvg, Finset.sum_sub_distrib, sub_div]
  simp only [pairDifference, mul_sub, hsub, spinAvg_pair _ _ _ _ (Finset.mem_univ _)
    (Finset.mem_univ _), partition, FoldedGraph.vacuum, FoldedGraph.pairValue]

private theorem sector_difference {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side)
    (S : Finset V) (σ : V → Bool) :
    spinAvg (fun τ => weight (doubled M.half) (M.side \ S) τ *
      pairDifference M i j (restore M S σ τ)) =
      2 * M.half.repPair 0 i j (M.side \ S) := by
  have hs (b : Bool) : DSS.sgn (!b) = -DSS.sgn b := by cases b <;> simp [DSS.sgn]
  by_cases h : j ∈ S
  · simp [pairDifference, restore_side M S _ _ hi, restore_side M S _ _ hj,
      restore_flip M S _ _ hj, h, repPair, spinAvg]
  have hj' : j ∈ M.side \ S := Finset.mem_sdiff.mpr ⟨hj, h⟩
  by_cases h' : i ∈ S
  · have he (τ : V → Bool) :
        weight (doubled M.half) (M.side \ S) τ * pairDifference M i j (restore M S σ τ) =
          2 * DSS.sgn (σ i) *
            (weight (doubled M.half) (M.side \ S) τ * DSS.sgn (τ j)) := by
      simp only [pairDifference, restore_side M S _ _ hi, restore_side M S _ _ hj,
        restore_flip M S _ _ hj, ite_eq_left h', ite_eq_right h, hs]
      ring
    simp_rw [he, spinAvg_const_mul, weight_eq, zeroFirst]
    simp [repPair, h']
  · have hi' : i ∈ M.side \ S := Finset.mem_sdiff.mpr ⟨hi, h'⟩
    have he (τ : V → Bool) :
        weight (doubled M.half) (M.side \ S) τ * pairDifference M i j (restore M S σ τ) =
          2 * (weight (doubled M.half) (M.side \ S) τ * (DSS.sgn (τ i) * DSS.sgn (τ j))) := by
      simp only [pairDifference, restore_side M S _ _ hi, restore_side M S _ _ hj,
        restore_flip M S _ _ hj, ite_eq_right h', ite_eq_right h, hs]
      ring
    simp_rw [he, spinAvg_const_mul, doubled_weight_eq, repPair, ite_eq_left (And.intro hi' hj')]

/-- Before exposure the mirror difference is twice the pair insertion
in the disagreement sector. This holds also for repeated sites. -/
theorem disagreement_pair (hm : Splits M) {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side) :
    2 * conv (fun S => partition (doubled M.half) (S ∪ M.plane))
      (M.half.repPair 0 i j) M.side =
      sectorMass M * (M.pairValue i j - M.pairValue i (M.flip j)) := by
  rw [sectorMass_eq M hm, mul_assoc, ← spinAvg_difference, ← sector_expansion M hm,
    conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  simp only [mul_assoc, spinAvg_const_mul, sector_difference M hi hj,
    spinAvg_mul_const, spinAvg_weight]
  ring

/-- Deleting the components attached to the plane in the agreement
sector converts the reflected difference into a positive average on
domains with the original couplings. A missing endpoint contributes zero. -/
theorem residual_pair (hm : Splits M) {i j : V} (hi : i ∈ M.side) (hj : j ∈ M.side) :
    (∑ A ∈ M.side.powerset, residualMass M A * M.full.domainCorr i j (M.side \ A)) =
      sectorMass M * (M.pairValue i j - M.pairValue i (M.flip j)) := by
  rw [← disagreement_pair M hm hi hj, partition_conv _ M.disjoint, conv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  have he : M.full.domainCorr i j (M.side \ A) = M.half.domainCorr i j (M.side \ A) := by
    simp only [domainCorr, corr, M.inner _ Finset.sdiff_subset]
  rw [he, mul_left_comm, doubled_pair]
  exact mul_assoc _ _ _

end UniqueCFT.Mirror
end
