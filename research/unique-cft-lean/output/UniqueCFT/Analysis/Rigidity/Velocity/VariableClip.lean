module

public import UniqueCFT.Analysis.Rigidity.Velocity.Localize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The budget for a projected displacement can vary in space.
Only the change of this budget is charged to an increment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Body

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L M m a b δ : ℝ} {x y u v : E}

theorem ratio_mul (ha : 0 ≤ a) (v : E) : ratio a v * ‖v‖ = min ‖v‖ a := by
  rw [← cap_norm ha,cap,norm_smul_of_nonneg (ratio_mem ha _).1]

theorem cap_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (v : E) :
    ‖cap b v - cap a v‖ ≤ |b-a| := by
  rw [cap,cap,← sub_smul,norm_smul,Real.norm_eq_abs,
    show |ratio b v - ratio a v| * ‖v‖ = |(ratio b v - ratio a v)*‖v‖| by
      rw [abs_mul,abs_of_nonneg (norm_nonneg v)],sub_mul,ratio_mul hb,ratio_mul ha]
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]

variable (B : Body E)

theorem clipped_diff (ha : 0 ≤ a) (hb : 0 ≤ b) (M : ℝ) (x u : E) :
    ‖B.clipped M b x u - B.clipped M a x u‖ ≤ |b-a| := by
  rw [clipped,clipped,add_sub_add_left_eq_sub,clip,clip,sub_sub_sub_cancel_left,norm_sub_rev]
  exact cap_diff ha hb _

theorem clipped_zero (M : ℝ) (x u : E) : B.clipped M 0 x u = u := by
  exact sub_eq_zero.mp (norm_eq_zero.mp ((B.clipped_control le_rfl M x u).antisymm (norm_nonneg _)))

theorem clipped_patch (M a : ℝ) (x u : E) :
    B.clipped M a x u = B.patch M (ratio a ((u-M • x)-B.project (u-M • x))) x u := by
  unfold clipped clip cap patch interpolate adjust
  module

theorem clipped_convex {S : Set E} (h : Convex ℝ S) (hu : u ∈ S)
    (hv : B.adjust M x u ∈ S) (ha : 0 ≤ a) :
    B.clipped M a x u ∈ S := by
  rw [clipped_patch,patch,interpolate]
  apply h hu hv (sub_nonneg.mpr (ratio_mem ha _).2) (ratio_mem ha _).1
  ring

theorem clipped_variable (h : Increment L m x y u v) (hl : L ≤ M)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : |b-a| ≤ δ * ‖y-x‖) :
    Increment M (m-δ) x y (B.clipped M a x u) (B.clipped M b y v) := by
  unfold Increment
  rw [show B.clipped M b y v-B.clipped M a x u-M • (y-x) =
      (B.clipped M a y v-B.clipped M a x u-M • (y-x))+
        (B.clipped M b y v-B.clipped M a y v) by module]
  exact (norm_add_le _ _).trans ((add_le_add (B.clipped_increment h hl ha)
    ((B.clipped_diff ha hb _ _ _).trans hd)).trans_eq (by ring))

end UniqueCFT.Rigidity.Velocity.Body
end
