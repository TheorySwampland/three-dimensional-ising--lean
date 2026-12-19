module

public import StressTensor.IsingIII.RealTime.Smear
public import StressTensor.IsingIII.RealTime.Oscillation.Operator.Test
import Mathlib.Tactic.Positivity

/-! Every fixed output band is a continuous bounded-operator-valued
Schwartz distribution. The input may have unbounded energy. The row
itself will be differentiated before using completeness of the bands. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.PointMatrix

open MeasureTheory Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped InnerProductSpace Topology ContDiff SchwartzMap

variable {R : WightmanFamily 2} (P : PointMatrix R) {x : GNS.space R}

def row (m : ℕ) (f : 𝓢(Point 2, ℂ)) := Schur.rowOp (P.smear f) m

theorem row_sum (m : ℕ) (f : 𝓢(Point 2, ℂ)) (z : GNS.space R) :
    HasSum (fun n => P.smear f m n z) (P.row m f z) :=
  (P.controlled f).row_apply m z

theorem field_row (f : 𝓢(Point 2, ℂ)) (hx : Smooth R x) (m : ℕ) :
    project R m (P.field f x) = P.row m f x :=
  (P.controlled f).project_row (spectrum R) hx m

theorem row_add (m : ℕ) (f g : 𝓢(Point 2, ℂ)) :
    P.row m (f+g) = P.row m f + P.row m g := by
  refine ((P.controlled (f+g)).row_operator m).unique ?_
  refine (((P.controlled f).row_operator m).add
    ((P.controlled g).row_operator m)).congr_fun fun n => ?_
  exact Oscillation.operator_add (spectrum R) m n _ (P.continuous m n) (fun y => P.bound y m n) f g

theorem row_smul (m : ℕ) (c : ℂ) (f : 𝓢(Point 2, ℂ)) :
    P.row m (c • f) = c • P.row m f := by
  refine ((P.controlled (c • f)).row_operator m).unique ?_
  refine (((P.controlled f).row_operator m).const_smul c).congr_fun fun n => ?_
  exact Oscillation.operator_smul (spectrum R) m n _ (P.continuous m n)
    (fun y => P.bound y m n) c f

theorem row_norm (m : ℕ) (f : 𝓢(Point 2, ℂ)) :
    ‖P.row m f‖ ≤ 8 * P.size f 5 * Schur.weight 3 m * Schur.mass := by
  have hh := P.controlled f
  obtain ⟨hs,hb⟩ := Schur.row m
  have hn := hh.nonneg 5
  have hw := Schur.weight_pos 3 m
  refine (norm_tsum_le_tsum_norm (hh.row_norm m)).trans ?_
  refine ((hh.row_norm m).tsum_le_tsum (hh.row_bound m) (hs.mul_left _)).trans ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

def rowCLM (m : ℕ) : 𝓢(Point 2, ℂ) →L[ℂ] (GNS.space R →L[ℂ] GNS.space R) := by
  let L : 𝓢(Point 2, ℂ) →ₗ[ℂ] (GNS.space R →L[ℂ] GNS.space R) :=
    { toFun := P.row m
      map_add' := P.row_add m
      map_smul' := P.row_smul m }
  refine ⟨L, continuous_of_continuousAt_zero L ?_⟩
  change Tendsto L (𝓝 0) (𝓝 (L 0))
  rw [map_zero]
  have ht := (((((Oscillation.continuous_testSize (F := ℂ) 5).tendsto 0).const_mul
    (Oscillation.decayCost 5)).mul_const P.cost).const_mul 8).mul_const (Schur.weight 3 m)
  refine squeeze_zero_norm (a := fun f => 8 * P.size f 5 * Schur.weight 3 m * Schur.mass)
    (P.row_norm m) ?_
  simpa only [size, map_zero, mul_zero, zero_mul] using ht.mul_const Schur.mass

theorem rowCLM_apply (m : ℕ) (f : 𝓢(Point 2, ℂ)) : P.rowCLM m f = P.row m f := rfl

theorem row_intertwine (f g : 𝓢(Point 2, ℂ)) (V : GNS.space R →L[ℂ] GNS.space R)
    (he : ∀ m n z, V (P.smear f m n z) = P.smear g m n (V z)) (m : ℕ) (z : GNS.space R) :
    V (P.row m f z) = P.row m g (V z) := by
  refine (V.hasSum (P.row_sum m f z)).unique ?_
  exact (P.row_sum m g (V z)).congr_fun (fun n => he m n z)

end StressTensor.IsingIII.RealTime.PointMatrix
end
