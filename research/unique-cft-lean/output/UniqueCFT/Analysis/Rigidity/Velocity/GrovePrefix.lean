module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveTransition
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectPrefix
import Mathlib.Tactic.Positivity

/-! A root satisfying every test down to depth n supplies actual
successive affine projections. The final leaf error is the
radius at depth n times the norm of that leaf's normal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Set E} {H : E → Set (E × ℝ)}
    {n B N : ℕ} {q δ R : ℝ}

theorem «prefix» (hN : Pass.Nets S N) (hS : Convex ℝ S)
    (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hs : 1 ≤ -Real.log R)
    (hb : Module.finrank ℝ E + 1 ≤ B) (hd : 0 ≤ δ)
    (hz : ∀ x ∈ S, (-Real.log R) • x ∈ K S H B q δ n R x) :
    ∃ U : ℕ → E → E, Pass.Tower S N q R δ U n ∧
      ∀ x ∈ S, ∀ h ∈ H x, 0 ≤ ⟪h.1,U n x⟫+h.2+δ*(q^n*R)*‖h.1‖ := by
  let J (i : ℕ) := K S H B q δ (n-i) (q^i*R)
  have h₀ : ∀ x ∈ S, (-Real.log R) • x ∈ J 0 x := by
    simpa only [J,Nat.sub_zero,pow_zero,one_mul] using hz
  have ht (i) (_ : i < n) (x) (_ : x ∈ S) : IsClosed (J (i+1) x) ∧ Convex ℝ (J (i+1) x) :=
    ⟨closed _ _ _ _ _ _ _ _,convex _ _ _ _ _ _ _ _⟩
  have hf (i) (hi : i < n) (x) (_ : x ∈ S) (u) (hu : u ∈ J i x) :
      ∃ w, ‖u-w‖ ≤ δ*(q^i*R) ∧ ∀ y ∈ S, ‖y-x‖ < 5*(q^i*R) →
        (-Real.log (q^i*R)) • (y-x)+w ∈ J (i+1) y := by
    unfold J at hu ⊢
    rw [show n-i = n-(i+1)+1 by omega] at hu
    obtain ⟨w,hw,hh⟩ := fit hb hd (mul_pos (pow_pos hq.1 i) hR) hu
    refine ⟨w,hw,fun y hy hy' => ?_⟩
    rw [pow_succ',mul_assoc]
    exact hh y hy hy'.le
  obtain ⟨U,hU,h⟩ := Pass.prefix hN hS hq hR hs h₀ ht hf
  refine ⟨U,hU,fun x hx => leaf (S := S) (q := q) (B := B) ?_⟩
  simpa only [J,Nat.sub_self] using h x hx

end UniqueCFT.Rigidity.Velocity.Grove
end
