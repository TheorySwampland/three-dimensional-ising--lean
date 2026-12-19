module

public import StressTensor.IsingIII.RealTime.Schur.Block
public import StressTensor.IsingIII.RealTime.Band.Graph
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The dense smooth domain of the original time evolution and the linear
action obtained from its bands. At every order the graph norm of the
output needs exactly three additional powers on the input. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : ℕ → ℕ → E →L[ℂ] E}
    {K L : ℕ → ℝ} {x y : E}

/-- Smooth vectors for the given group, as a complex linear subspace. -/
def smoothDomain (U : OneParameterUnitaryGroup E) : Submodule ℂ E where
  carrier := {x | SmoothVector U x}
  zero_mem' := by
    change ContDiff ℝ ∞ (fun t => U.U t 0)
    simp only [map_zero]
    exact contDiff_const
  add_mem' := by
    intro x y hx hy
    change ContDiff ℝ ∞ (fun t => U.U t (x + y))
    simp only [map_add]
    exact ContDiff.add (show SmoothVector U x from hx) (show SmoothVector U y from hy)
  smul_mem' := by
    intro c x hx
    change ContDiff ℝ ∞ (fun t => U.U t (c • x))
    simp only [map_smul]
    exact ContDiff.const_smul c (show SmoothVector U x from hx)

theorem mem_smoothDomain : x ∈ smoothDomain U ↔ SmoothVector U x := Iff.rfl

theorem dense_smoothDomain (hU : PositiveSpectrum U) : Dense (smoothDomain U : Set E) := by
  intro x
  refine mem_closure_of_tendsto (Band.tendsto_proj hU x) (Eventually.of_forall fun n => ?_)
  exact (smoothDomain U).sum_mem (fun i _ => Band.smooth hU (Band.proj_mem U i x))

theorem band_weight (U : OneParameterUnitaryGroup E) (m : ℕ) (x : E) :
    Band.weight U m x = (fun i => (weight m i * ‖Band.proj U i x‖)^2) := by
  funext i
  rw [Band.weight, weight, add_comm (i : ℝ) 1]

theorem smooth_weight (hU : PositiveSpectrum U) (hx : SmoothVector U x) (m : ℕ) :
    Summable (fun i => (weight m i * ‖Band.proj U i x‖)^2) := by
  rw [← band_weight]
  exact Band.weight_summable hU hx m

namespace Controlled

variable (hA : Controlled U A K) (hU : PositiveSpectrum U)

include hA

theorem row_sum (i : ℕ) (x : E) : Summable fun l => A i l x :=
  (hA.row_apply i x).summable

include hU

theorem hasSum (hx : SmoothVector U x) :
    HasSum (fun i => ∑' l, A i l x) (reconstruct A x) :=
  hA.sum_of_weight (m := 0) (smooth_weight hU hx 3)

theorem project (hx : SmoothVector U x) (i : ℕ) :
    Band.proj U i (reconstruct A x) = ∑' l, A i l x :=
  hA.project_of_weight (m := 0) (smooth_weight hU hx 3) i

theorem project_row (hx : SmoothVector U x) (i : ℕ) :
    Band.proj U i (reconstruct A x) = rowOp A i x :=
  (hA.project hU hx i).trans (hA.row_apply i x).tsum_eq

theorem graph (hx : SmoothVector U x) (m : ℕ) :
    Summable (Band.weight U m (reconstruct A x)) ∧
      (∑' i, Band.weight U m (reconstruct A x) i) ≤
        (cost * K (m + 5))^2 * ∑' l, Band.weight U (m + 3) x l := by
  simp only [band_weight]
  exact hA.weighted_output m (smooth_weight hU hx (m + 3))

theorem smooth (hx : SmoothVector U x) : SmoothVector U (reconstruct A x) :=
  (Band.smooth_iff hU _).mpr (fun m => (hA.graph hU hx m).1)

/-- The estimate uses the iterates of `1 + D` on the actual Hilbert space. -/
theorem loss (hx : SmoothVector U x) (m : ℕ) :
    ‖(Band.shift U)^[m] (reconstruct A x)‖ ≤
      2^m * cost * K (m + 5) * ‖(Band.shift U)^[m + 3] x‖ := by
  have hc := cost_pos
  have hk := hA.nonneg (m + 5)
  apply le_of_sq_le_sq _ (by positivity)
  have ht := (hA.graph hU hx m).2.trans
    (mul_le_mul_of_nonneg_left (Band.weight_le hU hx (m + 3)) (sq_nonneg _))
  refine (Band.shift_le hU (hA.smooth hU hx) m).trans
    ((mul_le_mul_of_nonneg_left ht (sq_nonneg _)).trans_eq ?_)
  ring

theorem reconstruct_add (hx : SmoothVector U x) (hy : SmoothVector U y) :
    reconstruct A (x + y) = reconstruct A x + reconstruct A y := by
  have hxy : SmoothVector U (x + y) := (smoothDomain U).add_mem hx hy
  refine Band.eq_of_proj hU fun i => ?_
  rw [map_add, hA.project_row hU hx, hA.project_row hU hy, hA.project_row hU hxy, map_add]

theorem reconstruct_smul (c : ℂ) (hx : SmoothVector U x) :
    reconstruct A (c • x) = c • reconstruct A x := by
  have hcx : SmoothVector U (c • x) := (smoothDomain U).smul_mem c hx
  refine Band.eq_of_proj hU fun i => ?_
  rw [map_smul, hA.project_row hU hx, hA.project_row hU hcx, map_smul]

/-- A single action on a common invariant dense domain. -/
def act (hA : Controlled U A K) (hU : PositiveSpectrum U) :
    smoothDomain U →ₗ[ℂ] smoothDomain U where
  toFun x := ⟨reconstruct A x.val, hA.smooth hU x.property⟩
  map_add' x y := Subtype.ext (hA.reconstruct_add hU x.property y.property)
  map_smul' c x := Subtype.ext (hA.reconstruct_smul hU c x.property)

theorem act_apply (x : smoothDomain U) : (hA.act hU x).val = reconstruct A x.val := rfl

end Controlled
end StressTensor.IsingIII.RealTime.Schur
end
