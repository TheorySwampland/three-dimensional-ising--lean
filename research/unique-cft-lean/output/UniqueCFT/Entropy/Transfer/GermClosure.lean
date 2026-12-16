module

public import UniqueCFT.Entropy.Transfer.GermField
public import UniqueCFT.Entropy.Kosaki.GermSup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Closure and bounded exhaustion of the plane information
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Coupling

open MeasureTheory Filter Metric Bornology QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology

theorem continuous_planeLift : Continuous planeLift := by
  refine continuous_pi fun i => ?_
  change Fin 3 at i
  fin_cases i
  · exact continuous_const
  · exact Complex.continuous_re
  exact Complex.continuous_im

theorem planeGerm_closure (U : Set ℂ) : planeGerm (closure U) = planeGerm U := by
  refine le_antisymm (iInf_mono fun j => localField_mono ?_) (planeGerm_mono subset_closure)
  have h := thickening_subset_of_subset (germWidth j)
    (image_closure_subset_closure_image (s := U) continuous_planeLift)
  rwa [thickening_closure] at h

theorem closure_truncation (U : Set ℂ) (j : ℕ) :
    closure U ∩ closedBall 0 (j : ℝ) ⊆ closure (U ∩ closedBall 0 ((j+1 : ℕ) : ℝ)) := by
  rintro z ⟨hz, hb⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨x, hx, hd⟩ := Metric.mem_closure_iff.mp hz (min ε 1) (lt_min hε one_pos)
  refine ⟨x, ⟨hx, mem_closedBall.mpr ?_⟩, hd.trans_le (min_le_left _ _)⟩
  push_cast
  have h := hd.trans_le (min_le_right _ _)
  linarith [mem_closedBall.mp hb, dist_triangle x z 0, dist_comm z x]

theorem localGerm_closure (U : Set ℂ) : localGerm (closure U) = localGerm U := by
  refine le_antisymm (iSup_le fun j => ?_) (localGerm_mono subset_closure)
  refine le_iSup_of_le (j+1) ?_
  exact (planeGerm_mono (closure_truncation U j)).trans_eq (planeGerm_closure _)

theorem localGerm_exhaustion (U : Set ℂ) :
    localGerm U = ⨆ j : ℕ, localGerm (U ∩ closedBall 0 j) := by
  unfold localGerm at *
  exact iSup_congr fun j => (localGerm_eq (U := U ∩ closedBall 0 j)
    (isBounded_closedBall.subset Set.inter_subset_right)).symm

theorem lp_localGerm (μ : Measure TemperedField) [IsFiniteMeasure μ] (U : Set ℂ) :
    lpMeas ℝ ℝ (localGerm U) 2 μ =
      (⨆ j : ℕ, lpMeas ℝ ℝ (localGerm (U ∩ closedBall 0 j)) 2 μ).topologicalClosure := by
  rw [localGerm_exhaustion U]
  apply Entropy.Kosaki.lpMeas_iSup μ (fun _ => localGerm_le _)
  exact fun _ _ h => localGerm_mono (fun _ hx => ⟨hx.1,
    closedBall_subset_closedBall (Nat.cast_le.mpr h) hx.2⟩)

end UniqueCFT.Coupling
end
