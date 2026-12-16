module

public import UniqueCFT.Lattice.Transfer.Proxy
public import UniqueCFT.Lattice.Transfer.Box
public import UniqueCFT.Entropy.StatePin
import Mathlib.Tactic.Ring

/-!
# The single-matrix vacuum insertion in the unpinned plane law
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Transfer Mixing MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open scoped Classical Matrix.Norms.L2Operator

variable {n : ℕ} {U M : Finset PlaneSite}

/-- A finite matrix acts on U. Only M is used to form its conditional vacuum. -/
def Transfer.insertAt (ν : ProbabilityMeasure (PlaneSite → Bool)) (M : Finset PlaneSite)
    (B : Matrix (Pattern U) (Pattern U) ℝ) (ω : PlaneSite → Bool) :=
  vacuumAction B (fun u => pair ν U M u (readPattern M ω)) (readPattern U ω)

namespace Record

variable (hk : (∅ : Finset PlaneSite) ⊆ planeBox n) (p : Pattern (∅ : Finset PlaneSite))

theorem empty_partition : planePinnedPartition hk p = freeBoxPartition n := by
  simp [planePinnedPartition, planeBoxEventWeight, freeBoxPartition]

theorem empty_table (v : Pattern (∅ : Finset PlaneSite)) (u : Pattern U) (m : Pattern M) :
    planePinnedTable hk p u v m = pair (planeBoxLaw n) U M u m := by
  rw [pair, planeBoxLaw_eventWeight n ((measurableSet_cylinder u).inter
    (measurableSet_cylinder m)), planePinnedTable, empty_partition]
  simp

theorem empty_average (f : BoxConfig n → ℝ) :
    boxAverage hk p f = DSS.average (boxJ n) 0 f := by
  have hpart : planePinnedPartition hk p = DSS.part (boxJ n) 0 := by
    rw [empty_partition]
    unfold freeBoxPartition DSS.part
    exact Finset.sum_congr (univ_eq _ _) fun σ _ => freeBoxWeight_mass σ
  unfold boxAverage DSS.average
  rw [hpart, Finset.sum_div]
  refine Finset.sum_congr (univ_eq _ _) fun σ _ => ?_
  have hσ : σ ∈ planeEvent n p := by simp [planeEvent]
  erw [ite_eq_left hσ]
  exact div_mul_eq_mul_div _ _ _

theorem empty_vacuum (L : Layout n ∅ U ∅ M) (B : Matrix (Pattern U) (Pattern U) ℝ)
    (σ : BoxConfig n) :
    L.vacuumValue p B σ = Transfer.insertAt (planeBoxLaw n) M B (planeBoxRead σ) := by
  simp only [Layout.vacuumValue, empty_table, Transfer.insertAt, readPlane]

end Record
end UniqueCFT
end
