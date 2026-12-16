module

public import UniqueCFT.Lattice.ExternalField.BandHit
public import UniqueCFT.Lattice.Observation.Pinned

/-!
# Integrable band costs under arbitrary random fields

The zero-field value bounds the cost uniformly. Finite sums give
measurability, with no conditions on the input distribution.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack
open MeasureTheory Filter

variable {V : Type*} [Fintype V]

theorem measurable_blockWeight (J : V → V → ℝ) (S T : Finset V)
    (u : ↥S → Bool) (v : ↥T → Bool) :
    Measurable (fun g => blockWeight J g S T u v) := by
  unfold blockWeight
  apply Finset.measurable_fun_sum
  intro σ _
  split
  · exact Erasure.measurable_mass J (H := id) (fun i => measurable_pi_apply i) σ
  · exact measurable_const

theorem measurable_contractField {W : Type} [Fintype W] [DecidableEq W] (S : Finset W) :
    Measurable (contractField S) := by
  apply Measurable.of_eval
  intro x
  unfold contractField
  apply Finset.measurable_fun_sum
  intro i _
  split
  · exact measurable_pi_apply i
  · exact measurable_const

variable {D : Finset Site} (o : Site) {r R : ℕ}

theorem measurable_bandCost (D : Finset Site) (o : Site) (r R : ℕ) :
    Measurable (bandCost D o r R) := by
  let P := measurable_blockWeight (coupling (graph D)) (surface D o r) (surface D o R)
  exact (((P ⊥ ⊥).mul (P ⊤ ⊤)).div ((P ⊥ ⊤).mul (P ⊤ ⊥))).log

theorem bandCost_le_zero_field (hr : r < R) (g : ↥D → ℝ) :
    bandCost D o r R g ≤ bandCost D o r R 0 := by
  let J := coupling (graph D)
  let S := surface D o r
  let T := surface D o R
  have hST := surface_disjoint D o hr
  have h := blockWeight_extreme_le_zero J (coupling_nonneg _) g S T hST
  have hp := blockWeight_pos J g S T hST
  apply Real.log_le_log (div_pos (mul_pos (hp _ _) (hp _ _)) (mul_pos (hp _ _) (hp _ _)))
  rw [mul_comm (blockWeight J g S T ⊥ ⊥), mul_comm (blockWeight J g S T ⊥ ⊤),
    mul_comm (blockWeight J 0 S T ⊥ ⊥), mul_comm (blockWeight J 0 S T ⊥ ⊤)]
  exact h

theorem integrable_bandCost (hr : r < R) (μ : Measure (↥D → ℝ)) [IsFiniteMeasure μ] :
    Integrable (bandCost D o r R) μ := by
  refine Integrable.of_bound (measurable_bandCost D o r R).aestronglyMeasurable
    (bandCost D o r R 0) (Eventually.of_forall fun g => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bandCost_nonneg o hr g)]
  exact bandCost_le_zero_field o hr g

end UniqueCFT.Mixing
end
