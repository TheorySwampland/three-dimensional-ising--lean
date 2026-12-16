module

public import UniqueCFT.Geometry.Cone.Angular.Branch
public import UniqueCFT.Geometry.Cone.Angular.Stack
import Mathlib.Tactic.Linarith

/-! The total change of a monotone profile pays for the discrepancy
of every dyadic sample sum. Splitting into two opposite half-turns
uses the valuation once. The two new discrepancies then telescope. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone.Angular

open MeasureTheory Set
open scoped Real

variable {S : Set (ℝ → ℝ)} {H : (ℝ → ℝ) → ℝ} (v : ProfileValue S H)
  {g : ℝ → ℝ → ℝ} (hg : MonotoneOn g (Icc 0 1)) (hm : MapsTo g (Icc 0 1) S)
  {φ ψ : ℝ → ℝ} (hφ : ∀ θ, shift g φ θ ∈ S) (hψ : ∀ θ, shift g ψ θ ∈ S)

private theorem shift_periodic (H : (ℝ → ℝ) → ℝ) (g : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) :
    Function.Periodic (H ∘ shift g φ) (2*π) := by
  intro θ
  apply congrArg H
  funext y
  rw [shift,shift,add_sub_right_comm, z,z,Real.cos_add_two_pi]

include v hg hφ

private theorem shifted_high (θ : ℝ) : shift (g ∘ high) (up φ) θ ∈ S := by
  rw [upper hg]
  exact v.sup _ _ (hφ _) (hφ _)

private theorem shifted_low (θ : ℝ) : shift (g ∘ low) (down φ) θ ∈ S := by
  rw [lower hg]
  exact v.inf _ _ (hφ _) (hφ _)

private theorem split (n : ℕ) (θ : ℝ) :
    stack (n+1) (H ∘ shift g φ) θ =
      stack n (H ∘ shift (g ∘ high) (up φ)) (2*θ) +
      stack n (H ∘ shift (g ∘ low) (down φ)) (2*θ) := by
  rw [stack_double,← stack_add]
  apply congrArg (fun f => stack n f (2*θ))
  funext x
  simpa only [Function.comp_apply,upper hg,lower hg] using
    v.split _ _ (hφ (x/2)) (hφ (x/2+π))

include hm

private theorem enclosed (θ : ℝ) :
    H (g 1) ≤ H (shift g φ θ) ∧ H (shift g φ θ) ≤ H (g 0) := by
  have hl : (0:ℝ) ∈ Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  have hu : (1:ℝ) ∈ Icc 0 1 := ⟨zero_le_one,le_rfl⟩
  exact ⟨v.mono (hφ θ) (hm hu) (fun y => hg (z_mem _) hu (z_mem _).2 y),
    v.mono (hm hl) (hφ θ) (fun y => hg hl (z_mem _) (z_mem _).1 y)⟩

private theorem bounded (θ : ℝ) :
    |(H ∘ shift g φ) θ| ≤ |H (g 0)| + |H (g 1)| := by
  obtain ⟨hl,hu⟩ := enclosed v hg hm hφ θ
  rw [Function.comp_apply,abs_le]
  exact ⟨by linarith only [hl,neg_le_abs (H (g 1)),abs_nonneg (H (g 0))],
    by linarith only [hu,le_abs_self (H (g 0)),abs_nonneg (H (g 1))]⟩

include hψ

theorem stack_oscillation (n : ℕ) (θ : ℝ) :
    |stack n (H ∘ shift g φ) θ - stack n (H ∘ shift g ψ) θ| ≤
      H (g 0) - H (g 1) := by
  induction n generalizing g φ ψ θ with
  | zero =>
    obtain ⟨a,b⟩ := enclosed v hg hm hφ θ
    obtain ⟨c,d⟩ := enclosed v hg hm hψ θ
    simp only [stack,Function.comp_apply,abs_le]
    constructor <;> linarith only [a,b,c,d]
  | succ n ih =>
    have hh := ih (hg.comp (high_mono.monotoneOn _) high_maps) (hm.comp high_maps)
      (shifted_high v hg hφ) (shifted_high v hg hψ) (2*θ)
    have hl := ih (hg.comp (low_mono.monotoneOn _) low_maps) (hm.comp low_maps)
      (shifted_low v hg hφ) (shifted_low v hg hψ) (2*θ)
    rw [split v hg hφ,split v hg hψ,add_sub_add_comm]
    refine (abs_add_le _ _).trans ((add_le_add hh hl).trans_eq ?_)
    simp only [Function.comp_apply,high_zero,high_one,low_zero,low_one]
    ring

/-- No regularity in the transverse parameter is needed. Only the
resulting two scalar angular functions have to be measurable. -/
theorem shift_equal_mean (h₁ : Measurable (H ∘ shift g φ))
    (h₂ : Measurable (H ∘ shift g ψ)) :
    EqualMean (H ∘ shift g φ) (H ∘ shift g ψ) :=
  mean_eq_of_stack (shift_periodic _ _ _) (shift_periodic _ _ _) h₁ h₂
    (bounded v hg hm hφ) (bounded v hg hm hψ) (stack_oscillation v hg hm hφ hψ)

end UniqueCFT.Geometry.Cone.Angular
end
