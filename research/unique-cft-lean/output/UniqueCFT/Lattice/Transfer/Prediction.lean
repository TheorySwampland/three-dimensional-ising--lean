module

public import UniqueCFT.Lattice.Transfer.FarBound
public import UniqueCFT.Lattice.Narrow.Separator
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.Linarith

/-!
# Almost optimal prediction from a large but fixed disk

The error relative to any lower-half predictor can be made arbitrarily
small, with the radius chosen before refining the lattice.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Transfer

open MeasureTheory Filter Metric Entropy Entropy.Kosaki Mixing Narrow.Germ
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius eventually_subset_box)
open scoped Topology

variable {ν : CriticalState} {a s D ε : ℝ} {S T A : Finset Site}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : Ω → SpinConfiguration}

theorem spin_prediction (q : Narrow.Power) (ha : 0 < a) (hs : a ≤ s)
    (hD : 0 < D) (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hS : ∀ i ∈ S, 0 ≤ i 0) (hA : ∀ i ∈ A, i 0 = 0) (hT : ∀ i ∈ T, i 0 ≤ 0)
    (hn : ∀ i ∈ S, ‖latticePoint a i‖ ≤ s)
    (hf : ∀ i ∈ S, ∀ j : Site, j 0 = 0 → j ∉ A → D ≤ a * (latticeRadius (j-i) : ℝ))
    (hσ : MeasurePreserving σ P ν.val.toMeasure)
    {F G : SpinConfiguration → ℝ} (lf : SpinLocal S F) (lg : SpinLocal T G)
    {u v : Lp ℝ 2 P} (hu : u =ᵐ[P] fun ω => F (σ ω)) (hv : v =ᵐ[P] fun ω => G (σ ω)) :
    dist u ((spinSpace hσ A).starProjection u) ^ 2 ≤
      (1 + q.C * (3*s / D) ^ q.α) * dist u v ^ 2 := by
  have hq := spin_projection_predicts hσ A lf hu
  rw [dist_sq_of_sample hσ (Reads.measurable lf) (Reads.measurable lg) hu hv,
    dist_sq_of_sample hσ (Reads.measurable lf)
      (Reads.measurable (recordPrediction_local ν.val S A F)) hu hq]
  refine recordMean_error_le ν.val ?_ lf lg
  intro x y z
  let C := 1 + q.C * (3*s / D) ^ q.α
  apply le_of_tendsto_of_tendsto
    ((tendsto_pair ν x y).mul (tendsto_pair ν z y))
    (((tendsto_triple ν x y z).const_mul C).mul
      (tendsto_eventProb ν (cylinder_local y) (measurableSet_cylinder y)))
  filter_upwards [eventually_subset_box A] with n h
  refine box_germ_lower hS hA hT h ?_ x y z
  apply q.physical ha hs hD hsmall
  · intro i hi j hj
    rw [← Observation.site_distance ha, dist_eq_norm]
    exact (norm_sub_le _ _).trans (by
      linarith only [hn _ (mem_boxFragment.mp hi), hn _ (mem_boxFragment.mp hj), ha, hs])
  intro i hi j hj
  exact hf _ (mem_boxFragment.mp hi) j.val
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.foldedBox_mem_plane.mp (Finset.mem_sdiff.mp hj).1)
    (mt mem_boxFragment.mpr (Finset.mem_sdiff.mp hj).2)

def diskRecord (ha : 0 < a) (R : ℝ) :=
  planeRecord (U := closedBall 0 R) isBounded_closedBall ha

theorem disk_prediction (q : Narrow.Power) (ha : 0 < a) (hs : a ≤ s)
    (hD : 0 < D) (hsmall : 3 * (q.b : ℝ) * s ≤ D)
    (hS : ∀ i ∈ S, 0 ≤ i 0) (hT : ∀ i ∈ T, i 0 ≤ 0)
    (hn : ∀ i ∈ S, ‖latticePoint a i‖ ≤ s)
    (hσ : MeasurePreserving σ P ν.val.toMeasure)
    {F G : SpinConfiguration → ℝ} (lf : SpinLocal S F) (lg : SpinLocal T G)
    {u v : Lp ℝ 2 P} (hu : u =ᵐ[P] fun ω => F (σ ω)) (hv : v =ᵐ[P] fun ω => G (σ ω)) :
    dist u ((spinSpace hσ (diskRecord ha (2 * (D+s)))).starProjection u) ^ 2 ≤
      (1 + q.C * (3*s / D) ^ q.α) * dist u v ^ 2 := by
  refine spin_prediction q ha hs hD hsmall hS
    (fun _ h => ((mem_planeRecord _ _).mp h).1) hT hn ?_ hσ lf lg hu hv
  intro i hi j hj h
  have hh : 2 * (D+s) < dist (planePoint a j) 0 := lt_of_not_ge fun he =>
    h ((mem_planeRecord _ _).mpr ⟨hj, mem_closedBall.mpr he⟩)
  have h' := dist_of_lift (planePoint a j) 0
  rw [lift_planePoint a hj, show lift 0 = 0 by ext k; fin_cases k <;> simp [lift]] at h'
  rw [← Observation.site_distance ha]
  have hh' := (dist_zero_right _).trans_le (hn i hi)
  linarith only [hh, h', hh', dist_triangle (latticePoint a j) (latticePoint a i) 0]

end UniqueCFT.Transfer
end
