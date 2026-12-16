module

public import UniqueCFT.Geometry.Pulse.SliceCone
public import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith

/-! Affine spacelike planes and interpolation through two points of
a strict graph with no increase of its Lipschitz constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Wedge Set
open scoped NNReal

structure Flat where
  linear : ℂ →L[ℝ] ℝ
  shift : ℝ

namespace Flat

def height (a : Flat) (z : ℂ) : ℝ := a.linear z + a.shift

def graph (a : Flat) : Set Point := {p | a.height (position p) = time p}

variable {k : ℝ≥0} {a b : Flat}

@[fun_prop]
theorem continuous_height (a : Flat) : Continuous a.height :=
  a.linear.continuous.add continuous_const

theorem graph_closed (a : Flat) : IsClosed a.graph :=
  isClosed_eq (a.continuous_height.comp continuous_position) continuous_time

theorem ext_height (h : a.height = b.height) : a = b := by
  have h₀ : a.shift = b.shift := by simpa [height] using congrFun h 0
  have hl : a.linear = b.linear := by
    ext z
    have he : a.linear z + a.shift = b.linear z + b.shift := congrFun h z
    rw [h₀] at he
    exact add_right_cancel he
  cases a
  cases b
  congr

theorem lipschitz (h : ‖a.linear‖ ≤ k) : LipschitzWith k a.height := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro x y
  rw [height, height, dist_add_right, dist_eq_norm, ← map_sub, dist_eq_norm]
  exact a.linear.le_of_opNorm_le h _

theorem interpolate {f : ℂ → ℝ} (hf : LipschitzWith k f) (z w : ℂ) :
    ∃ a : Flat, ‖a.linear‖ ≤ k ∧ a.height z = f z ∧ a.height w = f w := by
  by_cases he : z = w
  · exact ⟨⟨0, f w⟩, by simp, by simp [height, he], by simp [height]⟩
  obtain ⟨g, hg, hv⟩ := exists_dual_vector ℝ (z-w) (norm_ne_zero_iff.mpr (sub_ne_zero.mpr he))
  let L : ℂ →L[ℝ] ℝ := ((f z - f w) / ‖z-w‖) • g
  have hl : ‖L‖ ≤ k := by
    unfold L
    rw [norm_smul, hg, mul_one, Real.norm_eq_abs, abs_div,
      abs_norm, div_le_iff₀ (norm_sub_pos_iff.mpr he), ← Real.dist_eq, ← dist_eq_norm]
    exact hf.dist_le_mul _ _
  have hd : L z - L w = f z - f w := by
    rw [← map_sub]
    unfold L
    rw [smul_apply, hv, smul_eq_mul]
    exact div_mul_cancel₀ _ (norm_sub_pos_iff.mpr he).ne'
  refine ⟨⟨L, f w - L w⟩, hl, ?_, ?_⟩
  · change L z + (f w - L w) = f z
    linarith
  · change L w + (f w - L w) = f w
    linarith

end Flat
end UniqueCFT.Geometry.Pulse
end
