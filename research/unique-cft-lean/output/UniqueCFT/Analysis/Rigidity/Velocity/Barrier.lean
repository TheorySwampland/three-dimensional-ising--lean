module

public import UniqueCFT.Analysis.Rigidity.Velocity.Dual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel

/-! A scalar function of position and momentum suffices for simultaneous
motion. Its two monotonicity properties alternate along the chain.
No convexity or homogeneity in the momentum is required. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

structure Barrier (S : Set E) (F : E → ℝ) (C : ℝ) (H : E → E → ℝ) : Prop where
  zero : ∀ x ∈ S, H x 0 = 0
  move : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t →
    H x (t • (y-x)) + t*‖y-x‖^2/2 ≤ H y (t • (y-x))
  node : ∀ x ∈ S, ∀ w u : E, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    H x w + a*‖x‖^2/2 ≤ H x u + C*(‖x‖*‖w-u+b • gradient F x+a • x‖)

variable {S : Set E} {F : E → ℝ} {C : ℝ} {H : E → E → ℝ}

theorem Barrier.of_mono (hz : ∀ x ∈ S, H x 0 = 0)
    (hm : ∀ x ∈ S, ∀ y ∈ S, ∀ t : ℝ, 0 ≤ t →
      H x (t • (y-x)) + t*‖y-x‖^2/2 ≤ H y (t • (y-x)))
    (hr : ∀ x ∈ S, ∀ w : E, ∀ a : ℝ, 0 ≤ a → H x w + a*‖x‖^2/2 ≤ H x (w+a • x))
    (hg : ∀ x ∈ S, ∀ w : E, ∀ b : ℝ, 0 ≤ b → H x w ≤ H x (w+b • gradient F x))
    (hl : ∀ x ∈ S, ∀ u w : E, H x w - H x u ≤ C*(‖x‖*‖w-u‖)) :
    Barrier S F C H := by
  refine ⟨hz,hm,?_⟩
  intro x hx w u a b ha hb
  have he := hl x hx u (w + a • x + b • gradient F x)
  rw [show w+a • x+b • gradient F x-u = w-u+b • gradient F x+a • x by abel] at he
  exact ((hr x hx w a ha).trans (hg x hx _ b hb)).trans
    ((sub_le_iff_le_add'.mp he))

theorem Barrier.bound (h : Barrier S F C H)
    {n : ℕ} {p : ℕ → E} {l b a : ℕ → ℝ}
    (hp : ∀ i ≤ n, p i ∈ S) (hl : ∀ i, 0 ≤ l i) (he : l n = 0)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i) :
    ((∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) +
      (∑ i ∈ range (n+1), a i * ‖p i‖^2))/2 ≤
      C * (∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖) := by
  let w (i : ℕ) := l i • (p (i+1)-p i)
  let v (i : ℕ) := if i = 0 then 0 else l (i-1) • (p i-p (i-1))
  have hin : (∑ i ∈ range (n+1), H (p i) (v i)) =
      ∑ i ∈ range n, H (p (i+1)) (w i) := by
    rw [sum_range_succ']
    simp [v,w,h.zero _ (hp 0 (Nat.zero_le n))]
  have hout : (∑ i ∈ range (n+1), H (p i) (w i)) =
      ∑ i ∈ range n, H (p i) (w i) := by
    rw [sum_range_succ,show w n = 0 by simp [w,he],h.zero _ (hp n le_rfl),add_zero]
  have hv : (∑ i ∈ range n, (H (p i) (w i)+l i*‖p (i+1)-p i‖^2/2)) ≤
      ∑ i ∈ range n, H (p (i+1)) (w i) :=
    sum_le_sum fun i hi => h.move _ (hp i (mem_range.mp hi).le)
      _ (hp _ (mem_range.mp hi)) _ (hl i)
  have hu : (∑ i ∈ range (n+1), (H (p i) (v i)+a i*‖p i‖^2/2)) ≤
      ∑ i ∈ range (n+1), (H (p i) (w i)+C*(‖p i‖*‖force F p l b a i‖)) :=
    sum_le_sum fun i hi => h.node _ (hp i (Nat.le_of_lt_succ (mem_range.mp hi)))
      (v i) (w i) _ _ (ha i) (hb i)
  rw [sum_add_distrib,← sum_div] at hv
  rw [sum_add_distrib,sum_add_distrib,← sum_div,← mul_sum,hin,hout] at hu
  linarith only [hv,hu]

theorem Barrier.speed (h : Barrier S F C H) (hc : 0 ≤ C) : Chain.Speed S F C := by
  by_contra hf
  obtain ⟨n,p,l,b,a,hp,hl,he,hb,ha,ht⟩ := dual hc hf
  exact ht.not_ge (h.bound hp hl (he n le_rfl) hb ha)

end UniqueCFT.Rigidity.Velocity
end
