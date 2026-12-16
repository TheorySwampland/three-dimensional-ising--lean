module

public import UniqueCFT.Lattice.Report.Arc.Connection
public import UniqueCFT.Lattice.Report.Arc.Taper
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! In real coordinates the insertion part of the marked connection
is a finite lattice sum of translated pair operators. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Rigidity.Profile
open scoped TensorProduct

variable {A B H Y X : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    [AddCommGroup H] [Module ℝ H]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    (e : X ≃ₗ[ℝ] Mark B H) (D : Differential A B)
    (L : Local B Y →ₗ[B] Mark B H) (M : Mark A H →ₗ[A] Local A Y)
    (V : Local B Y) {n : ℕ}

def coordinateMark (T : Module.End B (Mark B H)) : X →L[ℝ] X :=
  (e.symm.toLinearMap.comp ((T.restrictScalars ℝ).comp e.toLinearMap)).toContinuousLinearMap

theorem coordinateMark_apply (T : Module.End B (Mark B H)) (x : X) :
    coordinateMark e T x = e.symm (T (e x)) := rfl

def pairOperator (U : Mark B H →ₗ[B] Local B Y) (z : Site) : X →L[ℝ] X :=
  coordinateMark e (L.comp (((prod B Y).flip (shiftA B Y z V)).comp U))

theorem pairOperator_apply (U : Mark B H →ₗ[B] Local B Y) (z : Site) (x : X) :
    pairOperator e L V U z x =
      e.symm (L (prod B Y (U (e x)) (shiftA B Y z V))) := rfl

theorem connection_sum (hn : 2 ≤ n) (j : ℕ) :
    coordinateMark e (connection D L M V (taper hn j 0)) =
      coordinateMark e (L.comp (D.dotMap M)) +
        ∑' z : Site, radialCut (((n:ℝ)^j)⁻¹ • realPoint z) •
          pairOperator e L V (D.lowerMap M) z := by
  let w := taper hn j 0
  have hw (z : Site) : radialCut (((n:ℝ)^j)⁻¹ • realPoint z) = w z := by
    rw [show w = taper hn j 0 from rfl, taper_apply, add_zero]
  simp only [hw]
  rw [tsum_eq_sum (s := w.support) (fun z hz => by
    rw [Finsupp.notMem_support_iff.mp hz, zero_smul])]
  apply ContinuousLinearMap.ext
  intro x
  rw [coordinateMark_apply,connection_apply,map_add,_root_.add_apply,
    coordinateMark_apply,LinearMap.comp_apply,_root_.sum_apply]
  simp only [weigh,map_sum,map_smul,_root_.smul_apply,pairOperator_apply]
  rfl

end UniqueCFT.Report.Arc
end
