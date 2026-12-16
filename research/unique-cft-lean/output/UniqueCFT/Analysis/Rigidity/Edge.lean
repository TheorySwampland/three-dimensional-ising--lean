module

public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Trapezoidal evaluation of a one-form on a chord. The circulation
of a triangle is exactly an alternating pair of first differences.
No derivative of a parametrizing surface enters the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Metric Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

abbrev Form (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := E → E →L[ℝ] ℝ

def edge (ω : Form E) (x y : E) := (ω x (y-x) + ω y (y-x))/2

theorem edge_self (ω : Form E) (x : E) : edge ω x x = 0 := by simp [edge]

theorem edge_swap (ω : Form E) (x y : E) : edge ω y x = -edge ω x y := by
  simp only [edge,map_sub]
  ring

theorem edge_identity (ω : Form E) (x y z : E) :
    2 * (edge ω x y + edge ω y z + edge ω z x) =
      (ω y - ω x) (z-x) - (ω z - ω x) (y-x) := by
  simp only [edge,map_sub,sub_apply]
  ring

theorem edge_le (ω : Form E) {x y : E} {B : ℝ}
    (hx : ‖ω x‖ ≤ B) (hy : ‖ω y‖ ≤ B) :
    |edge ω x y| ≤ B * ‖y-x‖ := by
  have h (z : E) (hz : ‖ω z‖ ≤ B) : |ω z (y-x)| ≤ B * ‖y-x‖ := by
    rw [← Real.norm_eq_abs]
    exact ((ω z).le_opNorm _).trans (mul_le_mul_of_nonneg_right hz (norm_nonneg _))
  rw [edge,abs_div,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  exact (div_le_iff₀ two_pos).mpr (by linarith only [abs_add_le (ω x (y-x)) (ω y (y-x)),h x hx,h y hy])

def Circulation (S : Set E) (v : E → ℝ) (ω : Form E) (K : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ > (0:ℝ), ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ‖y-x‖ ≤ δ → ‖z-x‖ ≤ δ →
    |edge ω x y + edge ω y z + edge ω z x| ≤ (K * v x + ε) * ‖y-x‖ * ‖z-x‖

variable {S : Set E} {ω : Form E} {v : E → ℝ} {K : ℝ}

/-- The derivative may be estimated only at the vertex. The
linearization error is needed on the two legs, not the diagonal. -/
theorem edge_triangle {A : E →L[ℝ] E →L[ℝ] ℝ} {x y z : E} {ε D : ℝ}
    (ha : ∀ a b, |A a b-A b a| ≤ 2*D*‖a‖*‖b‖)
    (hy : ‖ω y-ω x-A (y-x)‖ ≤ ε*‖y-x‖)
    (hz : ‖ω z-ω x-A (z-x)‖ ≤ ε*‖z-x‖) :
    |edge ω x y + edge ω y z + edge ω z x| ≤ (D + ε)*‖y-x‖*‖z-x‖ := by
  have h (x y : E) (L : E →L[ℝ] ℝ) (hl : ‖L‖ ≤ ε*‖x‖) : |L y| ≤ ε*‖x‖*‖y‖ := by
    rw [← Real.norm_eq_abs]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _))
  have h₁ := h _ (z-x) _ hy
  have h₂ := h _ (y-x) _ hz
  have h₃ := ha (y-x) (z-x)
  simp only [sub_apply] at h₁ h₂
  obtain ⟨h₁,h₁'⟩ := abs_le.mp h₁
  obtain ⟨h₂,h₂'⟩ := abs_le.mp h₂
  obtain ⟨h₃,h₃'⟩ := abs_le.mp h₃
  have he := edge_identity ω x y z
  simp only [sub_apply] at he
  rw [abs_le]
  constructor <;> linarith only [he,h₁,h₁',h₂,h₂',h₃,h₃']

/-- Uniform control of the first derivative on a compact convex set
gives the finite triangle estimate. -/
theorem circulation_of_derivative {A : E → E →L[ℝ] E →L[ℝ] ℝ}
    (hs : Convex ℝ S) (hc : IsCompact S)
    (hd : ∀ x ∈ S, HasFDerivAt ω (A x) x) (hA : ContinuousOn A S)
    (ha : ∀ x ∈ S, ∀ a b, |A x a b - A x b a| ≤ 2*(K*v x)*‖a‖*‖b‖) :
    Circulation S v ω K := by
  intro ε hε
  have hu : UniformContinuousOn A S := hc.uniformContinuousOn_of_continuous (f := A) hA
  obtain ⟨δ,hδ,h⟩ := (Metric.uniformContinuousOn_iff (f := A)).mp hu ε hε
  refine ⟨δ/2,half_pos hδ,?_⟩
  intro x hx y hy z hz hxy hxz
  have ht (u : E) (hu : u ∈ S) (hxu : ‖u-x‖ ≤ δ/2) :
      ‖ω u-ω x-A x (u-x)‖ ≤ ε*‖u-x‖ := by
    have he := hs.inter (convex_closedBall x (δ/2))
    refine Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le' (f := ω) (f' := A) (φ := A x)
      (s := S ∩ closedBall x (δ/2)) (fun a h => (hd a h.1).hasFDerivWithinAt) ?_ he
      (show x ∈ S ∩ closedBall x (δ/2) from ⟨hx,mem_closedBall_self (half_pos hδ).le⟩)
      (show u ∈ S ∩ closedBall x (δ/2) from ⟨hu,by rwa [mem_closedBall,dist_eq_norm]⟩)
    intro a ha
    rw [← dist_eq_norm]
    exact (h a ha.1 x hx ((mem_closedBall.mp ha.2).trans_lt (half_lt_self hδ))).le
  exact edge_triangle (ha x hx) (ht _ hy hxy) (ht _ hz hxz)

end UniqueCFT.Rigidity
end
