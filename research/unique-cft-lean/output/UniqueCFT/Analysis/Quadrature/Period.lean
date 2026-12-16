module

public import Mathlib.Algebra.Field.Periodic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The oscillation of a periodic vector-valued function is controlled
by its fourth derivative. Rolle's theorem is applied to a norming real
functional separately at each observation point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Quadrature

open Set Function

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g h : ℝ → E} {M p : ℝ}

theorem period_derivative (hp : Periodic f p)
    (hd : ∀ x, HasDerivAt f (g x) x) : Periodic g p := by
  intro x
  have he := (hd (x+p)).comp_add_const x p
  rw [hp.funext] at he
  exact he.unique (hd x)

theorem oscillation (hp : Periodic f p) (ht : 0 < p)
    (hd : ∀ x, HasDerivAt f (g x) x) (hb : ∀ x, ‖g x‖ ≤ M) (x y : ℝ) :
    ‖f x - f y‖ ≤ p*M := by
  obtain ⟨z,hz,he⟩ := hp.exists_mem_Ico ht x y
  have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f) (f' := g) (C := M) (fun t _ => (hd t).hasDerivWithinAt)
    (fun t _ => hb t) convex_univ (mem_univ y) (mem_univ z)
  have hM := (norm_nonneg _).trans (hb y)
  rw [he,mul_comm]
  rw [Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hz.1)] at hm
  exact hm.trans (mul_le_mul_of_nonneg_left (by linarith only [hz.2]) hM)

theorem lower_derivative (hp : Periodic f p) (ht : 0 < p)
    (hd : ∀ x, HasDerivAt f (g x) x) (he : ∀ x, HasDerivAt g (h x) x)
    (hb : ∀ x, ‖h x‖ ≤ M) (x : ℝ) : ‖g x‖ ≤ p*M := by
  obtain ⟨φ,hφ,hx⟩ := exists_dual_vector'' ℝ (g x)
  rw [RCLike.ofReal_real_eq_id,id_eq] at hx
  have hr (t : ℝ) : HasDerivAt (φ ∘ f) (φ (g t)) t :=
    φ.hasFDerivAt.comp_hasDerivAt t (hd t)
  obtain ⟨z,_,hz⟩ := exists_hasDerivAt_eq_zero (f' := φ ∘ g) (lt_add_of_pos_right x ht)
    (fun t _ => (hr t).continuousAt.continuousWithinAt)
    (congrArg φ (hp x).symm) (fun t _ => hr t)
  change φ (g z) = 0 at hz
  calc
    ‖g x‖ = ‖φ (g x - g z)‖ := by rw [map_sub,hz,sub_zero,hx,norm_norm]
    _ ≤ ‖g x - g z‖ := (φ.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) hφ)
    _ ≤ p*M := oscillation (period_derivative hp hd) ht he hb x z

theorem fourth_oscillation {f₀ f₁ f₂ f₃ f₄ : ℝ → E} (hp : Periodic f₀ p) (ht : 0 < p)
    (h₀ : ∀ x, HasDerivAt f₀ (f₁ x) x) (h₁ : ∀ x, HasDerivAt f₁ (f₂ x) x)
    (h₂ : ∀ x, HasDerivAt f₂ (f₃ x) x) (h₃ : ∀ x, HasDerivAt f₃ (f₄ x) x)
    (hb : ∀ x, ‖f₄ x‖ ≤ M) (x y : ℝ) : ‖f₀ x - f₀ y‖ ≤ p^4*M := by
  have hp₁ := period_derivative hp h₀
  have hp₂ := period_derivative hp₁ h₁
  have hb₃ := lower_derivative hp₂ ht h₂ h₃ hb
  have hb₂ := lower_derivative hp₁ ht h₁ h₂ hb₃
  have hb₁ := lower_derivative hp ht h₀ h₁ hb₂
  exact (oscillation hp ht h₀ hb₁ x y).trans_eq (by ring)

end UniqueCFT.Rigidity.Quadrature
end
