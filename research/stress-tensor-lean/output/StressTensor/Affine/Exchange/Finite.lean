module

public import StressTensor.Affine.Exchange.Center
public import StressTensor.Local.Exchange

/-! The two finite report tables for a grid change and a precision change.
The independent priority orders act on the same spin configuration. The
precision comparison keeps its column correction as an explicit observable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal)
open StressTensor.Local (doubleIncrement average_apply)
open scoped NNRat

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (ν : CriticalState) (D : Finset Site) (b : Site → ℝ) (p : ↥D → ι) (q : ↥D → κ)

/-- True signal only on the intersection of the two visible subgrids. -/
def grid (P : Finset ι) (Q : Finset κ) : Operator :=
  centered ν D b (visible D p P ∩ visible D q Q)

theorem grid_identity (X : ι → Speed) (Y : κ → Speed) :
    (∑ i, cell ν D b (X i) 0 p i) - (∑ j, cell ν D b (Y j) 0 q j) =
      ∑ j, ∑ i, doubleIncrement (grid ν D b p q) i j (X i - Y j) := by
  have hp (P) : grid ν D b p q P ∅ = grid ν D b p q ∅ ∅ := by
    simp [grid, visible_empty]
  have hq (Q) : grid ν D b p q ∅ Q = grid ν D b p q ∅ ∅ := by
    simp [grid, visible_empty]
  rw [← Local.exchange_grid _ X Y hp hq]
  have hcol : grid ν D b p q Finset.univ =
      fun Q => centered ν D b (visible D q Q) := by
    funext Q; simp only [grid, visible_full, Finset.univ_inter]
  have hrow : (fun P => grid ν D b p q P Finset.univ) =
      fun P => centered ν D b (visible D p P) := by
    funext P; simp only [grid, visible_full, Finset.inter_univ]
  simp only [hrow, hcol, centered_increment]

variable (c : Finset κ → Site → ℝ)

/-- A second mask determines the precision. Choose c to be the precision
of the orthogonally combined channels on each visible set. -/
def precision (P : Finset ι) (Q : Finset κ) : Operator :=
  centered ν D (c Q) (visible D p P)

/-- Score of a precision increase with all spin coordinates visible. This
is not set to zero prior to pairing with the exterior test. -/
def column (j : κ) : Operator :=
  averageIncrement (fun Q => centered ν D (c Q) Finset.univ) j

theorem column_apply (j : κ) (u : Speed) :
    column ν D c j u = averageIncrement (fun Q => meanScore ν D (c Q) u 0 Finset.univ) j := by
  rw [column, average_apply]
  simp only [centered_full]

theorem precision_identity (X : ι → Speed) (Y : κ → Speed) :
    (∑ i, cell ν D (c Finset.univ) (X i) 0 p i) -
      (∑ i, cell ν D (c ∅) (X i) 0 p i) =
      (∑ j, ∑ i, doubleIncrement (precision ν D p c) i j (X i - Y j)) +
        ∑ j, column ν D c j (Y j) := by
  rw [← Local.weighted_exchange _ X Y]
  have hempty : precision ν D p c ∅ = fun _ => 0 := by
    funext Q; simp only [precision, visible_empty, centered_empty]
  have hfull : precision ν D p c Finset.univ = fun Q => centered ν D (c Q) Finset.univ := by
    funext Q; simp only [precision, visible_full]
  have hr (Q : Finset κ) (i : ι) (u : Speed) :
      averageIncrement (fun P => precision ν D p c P Q) i u = cell ν D (c Q) u 0 p i :=
    centered_increment ν D (c Q) p i u
  simp only [hempty, hfull, Local.average_constant, sub_zero, LinearMap.sub_apply,
    hr, Finset.sum_sub_distrib, column, sub_add_cancel]

theorem constant_difference (A B : Tensor) (o : Site) :
    velocity A o - velocity B o = velocity (A - B) o := by
  funext i
  exact (Matrix.sub_mulVec A B _).symm

/-- Move the velocity origin of each mixed increment independently.
Both the local and the translation parts are still evaluated on the
same four masks. -/
theorem split_origin (L : Finset ι → Finset κ → Operator) (i : ι) (j : κ)
    (A B : Tensor) (o z : Site) :
    doubleIncrement L i j (velocity A o - velocity B o) =
      doubleIncrement L i j (velocity (A - B) z) +
      doubleIncrement L i j (fun _ => velocity (A - B) o z) := by
  rw [constant_difference, ← map_add]
  exact congrArg (fun v : Speed => doubleIncrement L i j v) (velocity_shift (A - B) z o)

omit [Fintype ι] [Fintype κ] in
theorem grid_local (P : Finset ι) (Q : Finset κ) (u : Speed) :
    SpinLocal D (grid ν D b p q P Q u) := centered_local ν D b _ u

omit [Fintype ι] [Fintype κ] [DecidableEq κ] in
theorem precision_local (P : Finset ι) (Q : Finset κ) (u : Speed) :
    SpinLocal D (precision ν D p c P Q u) := centered_local ν D _ _ u

theorem double_local {L : Finset ι → Finset κ → Operator}
    (hl : ∀ P Q u, SpinLocal D (L P Q u)) (i : ι) (j : κ) (u : Speed) :
    SpinLocal D (doubleIncrement L i j u) := by
  rw [doubleIncrement, average_apply]
  refine average_local D (fun P => ?_) _
  rw [average_apply]
  exact average_local D (fun Q => hl P Q u) _

theorem column_local (j : κ) (u : Speed) : SpinLocal D (column ν D c j u) := by
  rw [column_apply]
  exact average_local D (fun Q => meanScore_local ν D (c Q) u 0 _) _

end StressTensor.Affine.Exchange
end
