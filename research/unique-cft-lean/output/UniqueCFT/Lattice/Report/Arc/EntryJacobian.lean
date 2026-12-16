module

public import UniqueCFT.Lattice.Report.Arc.CoordinateBasis
public import UniqueCFT.Lattice.Report.Arc.CoordinateEquation
public import UniqueCFT.Analysis.Rigidity.Arc.QuotientTest

/-! The universal center point and its derivative in the exact
quotient ring used by the analytic pairing test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Report.Null Report.Arc Module
open _root_.UniqueCFT.Rigidity.Arc.QuotientRing
open scoped TensorProduct

variable {E σ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype σ] [DecidableEq σ] (b : Basis σ ℝ E) (F : E → E) (N : ℕ) (hz : F 0 = 0)

abbrev entryBase : Report.Null.Base (EntryRing b F N) :=
  equationBase b.equivFunL F N hz

abbrev entryPoint : EntryRing b F N ⊗[ℝ] E :=
  equationPoint b.equivFunL F N

theorem entry_residue :
    coefficient (entryBase b F N hz).residue.toLinearMap (entryPoint b F N) = 0 :=
  equation_residue b.equivFunL F N hz

theorem entry_solve (ha : AnalyticAt ℝ F 0) :
    taylorValue (entryBase b F N hz) (entryPoint b F N) F = 0 := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  exact equation_solve b.equivFunL F N hz ha

theorem entry_jacobian_read (ha : AnalyticAt ℝ F 0)
    (l : EntryRing b F N →ₗ[ℝ] ℝ) (i j : σ) :
    b.repr (coefficient l (taylorMap (entryBase b F N hz) (entryPoint b F N)
      F (1 ⊗ₜ[ℝ] b j))) i = l (read (realResidual b F) N (realColumn b F i j)) := by
  have : FiniteDimensional ℝ E := b.finiteDimensional_of_finite
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have h := coordinate_taylorMap _ b.equivFunL _
    (variable_residue b.equivFunL F N hz) ha l i j
  rw [basisAt_eq,coordinateJacobian_eq,
    equation_taylor b.equivFunL F N hz (analytic_column b ha i j)] at h
  exact h

theorem entry_jacobian (ha : AnalyticAt ℝ F 0) (j : σ) :
    taylorMap (entryBase b F N hz) (entryPoint b F N) F (1 ⊗ₜ[ℝ] b j) =
      ∑ i, read (realResidual b F) N (realColumn b F i j) ⊗ₜ[ℝ] b i := by
  apply sub_eq_zero.mp
  apply coefficient_ext
  intro l
  rw [map_sub,sub_eq_zero]
  exact b.ext_elem fun i => (entry_jacobian_read b F N hz ha l i j).trans
    (tensor_column b (fun k => read (realResidual b F) N (realColumn b F k j)) l i).symm

end UniqueCFT.Rigidity.Arc
end
