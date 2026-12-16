module

public import UniqueCFT.Geometry.Wedge.Net
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compact piecewise affine profiles

A finite maximum of nonnegative triangular tents is enough for the
weighted approximation argument. This class does not require a mesh.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

def tent (z h k : ℝ) (x : ℝ) : ℝ := max 0 (h - k*|x-z|)

/-- Nonnegative compact profiles obtained using finitely many affine pieces. -/
inductive Roof : Profile → Prop
  | zero : Roof 0
  | hat {z h k : ℝ} (hh : 0 ≤ h) (hk : 0 < k) : Roof (tent z h k)
  | join {f g : Profile} (hf : Roof f) (hg : Roof g) : Roof (fun x => max (f x) (g x))

variable {f g : Profile} {z h k : ℝ}

theorem continuous_tent (z h k : ℝ) : Continuous (tent z h k) :=
  continuous_const.max (continuous_const.sub
    (continuous_const.mul (continuous_id.sub continuous_const).abs))

theorem tent_slope (z h : ℝ) (hk : 0 < k) : Slope (tent z h k) k := by
  intro x y
  apply (abs_max_sub_max_le_max _ _ _ _).trans
  apply max_le
  · rw [sub_self, abs_zero]
    exact mul_nonneg hk.le (abs_nonneg _)
  · rw [show h-k*|y-z|-(h-k*|x-z|) = k*(|x-z| - |y-z|) by ring,
      abs_mul, abs_of_pos hk]
    apply mul_le_mul_of_nonneg_left _ hk.le
    simpa only [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (x-z) (y-z)

namespace Roof

theorem continuous (hf : Roof f) : Continuous f := by
  induction hf with
  | zero => exact continuous_const
  | hat => exact continuous_tent _ _ _
  | join _ _ h₁ h₂ => exact h₁.max h₂

theorem nonneg (hf : Roof f) (x : ℝ) : 0 ≤ f x := by
  induction hf with
  | zero => exact le_rfl
  | hat => exact le_max_left _ _
  | join _ _ h₁ _ => exact h₁.trans (le_max_left _ _)

theorem height (hf : Roof f) : ∃ M : ℝ, 0 < M ∧ ∀ x, f x ≤ M := by
  induction hf with
  | zero => exact ⟨1, one_pos, fun _ => zero_le_one⟩
  | @hat z h k hh hk =>
    refine ⟨h+1, by positivity, fun x => max_le (by positivity) ?_⟩
    exact (sub_le_self _ (mul_nonneg hk.le (abs_nonneg _))).trans (le_add_of_nonneg_right zero_le_one)
  | join _ _ h₁ h₂ =>
    obtain ⟨m, hm, h₁⟩ := h₁
    obtain ⟨n, hn, h₂⟩ := h₂
    exact ⟨max m n, hm.trans_le (le_max_left _ _), fun x => max_le_max (h₁ x) (h₂ x)⟩

theorem compact (hf : Roof f) : ∃ R : ℝ, 0 < R ∧ ∀ x, R ≤ |x| → f x = 0 := by
  induction hf with
  | zero => exact ⟨1, one_pos, fun _ _ => rfl⟩
  | @hat z h k hh hk =>
    refine ⟨|z| + h/k + 1, by positivity, fun x hx => max_eq_left ?_⟩
    have hb : h/k ≤ |x-z| := by linarith only [hx, abs_sub_abs_le_abs_sub x z]
    have he := (div_le_iff₀ hk).mp hb
    linarith
  | join _ _ h₁ h₂ =>
    obtain ⟨m, hm, h₁⟩ := h₁
    obtain ⟨n, hn, h₂⟩ := h₂
    refine ⟨max m n, hm.trans_le (le_max_left _ _), fun x hx => ?_⟩
    exact (congrArg₂ max (h₁ _ (le_trans (le_max_left _ _) hx))
      (h₂ _ (le_trans (le_max_right _ _) hx))).trans (max_self 0)

theorem slope (hf : Roof f) : ∃ L : ℝ, 0 ≤ L ∧ Slope f L := by
  induction hf with
  | zero => exact ⟨0, le_rfl, fun x y => by simp⟩
  | hat _ hk => exact ⟨_, hk.le, tent_slope _ _ hk⟩
  | join _ _ h₁ h₂ =>
    obtain ⟨m, hm, h₁⟩ := h₁
    obtain ⟨n, hn, h₂⟩ := h₂
    refine ⟨max m n, hm.trans (le_max_left _ _), fun x y => ?_⟩
    exact (abs_max_sub_max_le_max _ _ _ _).trans (max_le
      ((h₁ _ _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)))
      ((h₂ _ _).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _))))

end Roof
end UniqueCFT.Geometry.Wedge
end
