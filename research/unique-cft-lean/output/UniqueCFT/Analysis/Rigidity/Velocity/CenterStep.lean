module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Moving the anchor by convex mixing along a path. The old field
has twice the admissible error radius, while a field based at the
new point needs only the original radius. The mixing coefficient
pays for the change of center out of this difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Nearby (S : Set E) (v : E → E) (m δ r : ℝ) (x : E) (W : E → E) : Prop where
  mono : ∀ y z : E, m*‖z-y‖^2 ≤ ⟪z-y,W z-W y⟫
  bound : ∀ z ∈ S, ‖W z-v z‖ ≤ δ*(r+‖z-x‖)

namespace Nearby

variable {S : Set E} {v W U : E → E} {x y : E} {m δ r s d : ℝ}

private theorem fraction (hs : 0 ≤ s) (hd : 0 ≤ d) :
    ∃ t ∈ Icc (0:ℝ) 1, t*(s+3*d) = 3*d := by
  rcases hd.eq_or_lt with h|h
  · exact ⟨0,left_mem_Icc.mpr zero_le_one,by rw [zero_mul,← h,mul_zero]⟩
  have hp : 0 < 3*d := by linarith only [h]
  have hh := add_pos_of_nonneg_of_pos hs hp
  exact ⟨3*d/(s+3*d),⟨(div_pos hp hh).le,(div_le_one hh).mpr
    (le_add_of_nonneg_left hs)⟩,div_mul_cancel₀ _ hh.ne'⟩

theorem double (h : Nearby S v m δ r x W) (hδ : 0 ≤ δ) (hr : 0 ≤ r) :
    Nearby S v m δ (2*r) x W :=
  ⟨h.mono,fun z hz => (h.bound z hz).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (by linarith only [hr]) _) hδ)⟩

theorem move (h : Nearby S v m δ (2*r) x W) (k : Nearby S v m δ s y U)
    (hy : y ∈ S) (hδ : 0 ≤ δ) (hs : 0 ≤ s) (hr : r ≤ s+‖y-x‖) :
    ∃ T, Nearby S v m δ (2*s) y T ∧ ‖T y-W y‖ ≤ 9*δ*‖y-x‖ := by
  let d := ‖y-x‖
  have hd : 0 ≤ d := norm_nonneg _
  obtain ⟨t,ht,he⟩ := fraction hs hd
  let T (z : E) := (1-t) • W z + t • U z
  have ht' := sub_nonneg.mpr ht.2
  refine ⟨T,⟨?_,?_⟩,?_⟩
  · intro z a
    rw [show T a-T z = (1-t) • (W a-W z)+t • (U a-U z) by unfold T; module,
      inner_add_right,real_inner_smul_right,real_inner_smul_right]
    linarith only [mul_le_mul_of_nonneg_left (h.mono z a) ht',
      mul_le_mul_of_nonneg_left (k.mono z a) ht.1]
  · intro z hz
    have hl : 2*r+‖z-x‖ ≤ 2*s+3*d+‖z-y‖ := by
      have hx := norm_sub_le_norm_sub_add_norm_sub z y x
      unfold d
      linarith only [hr,hx]
    have hb := (h.bound z hz).trans (mul_le_mul_of_nonneg_left hl hδ)
    rw [show T z-v z = (1-t) • (W z-v z)+t • (U z-v z) by unfold T; module]
    apply (norm_add_le _ _).trans
    rw [norm_smul_of_nonneg ht',norm_smul_of_nonneg ht.1]
    apply (add_le_add (mul_le_mul_of_nonneg_left hb ht')
      (mul_le_mul_of_nonneg_left (k.bound z hz) ht.1)).trans
    linarith only [congrArg (fun b => δ*b) he]
  have hb := k.bound y hy
  rw [sub_self,norm_zero,add_zero] at hb
  have hh := norm_sub_le_norm_sub_add_norm_sub (U y) (v y) (W y)
  rw [norm_sub_rev (v y) (W y)] at hh
  have hu : ‖U y-W y‖ ≤ δ*(3*s+3*d) := by
    apply (hh.trans (add_le_add hb (h.bound y hy))).trans
    unfold d
    linarith only [mul_le_mul_of_nonneg_left hr hδ]
  rw [show T y-W y = t • (U y-W y) by unfold T; module,norm_smul_of_nonneg ht.1]
  apply (mul_le_mul_of_nonneg_left hu ht.1).trans
  have hv : 3*s+3*d ≤ 3*(s+3*d) := by linarith only [hd]
  have hv' := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hδ) ht.1
  change _ ≤ 9*δ*d
  linarith only [hv',congrArg (fun b => δ*b) he]

end Nearby
end UniqueCFT.Rigidity.Velocity
end
