module

public import UniqueCFT.Analysis.Rigidity.Chain.Bound
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A triangle carries a freely chosen shear along its first leg.
The alternating derivative ignores this shear exactly. Only the
Taylor remainder uses the product of the unsheared leg lengths. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain

open Set Filter

structure Tile (E : Type*) where
  x : E
  y : E
  z : E
  shear : ℝ

namespace Tile

variable {E : Type*} [NormedAddCommGroup E]

def In (S : Set E) (T : Tile E) : Prop := T.x ∈ S ∧ T.y ∈ S ∧ T.z ∈ S

def side (T : Tile E) := max ‖T.y-T.x‖ ‖T.z-T.x‖

def weight (T : Tile E) (φ : E → E → ℝ) := φ T.x T.y + φ T.y T.z + φ T.z T.x

variable [NormedSpace ℝ E]

def area (T : Tile E) := ‖T.y-T.x‖*‖T.z-T.x-T.shear • (T.y-T.x)‖

def error (T : Tile E) (σ : ℝ → ℝ) := σ T.side * ‖T.y-T.x‖ * ‖T.z-T.x‖

def mass (T : Tile E) (v : E → ℝ) (σ : ℝ → ℝ) := v T.x*T.area + T.error σ

theorem area_nonneg (T : Tile E) : 0 ≤ T.area := mul_nonneg (norm_nonneg _) (norm_nonneg _)

omit [NormedSpace ℝ E] in
theorem error_nonneg (T : Tile E) {σ : ℝ → ℝ} (h : ∀ t, 0 ≤ σ t) :
    0 ≤ T.error σ := mul_nonneg (mul_nonneg (h _) (norm_nonneg _)) (norm_nonneg _)

private theorem shear_invariance (A : E →L[ℝ] E →L[ℝ] ℝ) (u w : E) (c : ℝ) :
    A u (w-c • u)-A (w-c • u) u = A u w-A w u := by
  simp only [map_sub,map_smul,sub_apply,smul_apply,smul_eq_mul]
  ring

theorem bound {ω : Form E} {A : E →L[ℝ] E →L[ℝ] ℝ} (T : Tile E)
    {v : E → ℝ} {K : ℝ} {σ : ℝ → ℝ}
    (hA : ∀ a b, |A a b-A b a| ≤ 2*(K*v T.x)*‖a‖*‖b‖)
    (hy : ‖ω T.y-ω T.x-A (T.y-T.x)‖ ≤ σ T.side*‖T.y-T.x‖)
    (hz : ‖ω T.z-ω T.x-A (T.z-T.x)‖ ≤ σ T.side*‖T.z-T.x‖) :
    |T.weight (edge ω)| ≤ K*(v T.x*T.area) + T.error σ := by
  have h₁ := (ω T.y-ω T.x-A (T.y-T.x)).le_of_opNorm_le hy (T.z-T.x)
  have h₂ := (ω T.z-ω T.x-A (T.z-T.x)).le_of_opNorm_le hz (T.y-T.x)
  have h₃ := hA (T.y-T.x) (T.z-T.x-T.shear • (T.y-T.x))
  rw [shear_invariance] at h₃
  rw [Real.norm_eq_abs] at h₁ h₂
  have he := edge_identity ω T.x T.y T.z
  simp only [sub_apply] at he h₁ h₂
  unfold weight area error
  rw [abs_le]
  constructor <;> linarith only [he,(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,(abs_le.mp h₃).1,(abs_le.mp h₃).2]

end Tile

end UniqueCFT.Rigidity.Chain
end
