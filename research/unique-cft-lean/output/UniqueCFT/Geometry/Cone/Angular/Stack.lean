module

public import UniqueCFT.Geometry.Cone.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A dyadic family of rotated samples on a circle. An error in the
unnormalized sum that stays bounded at every depth disappears from
the angular mean. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Cone.Angular

open MeasureTheory Filter
open scoped Real Topology

/-- Sum over a regular polygon, with a free angular offset. -/
def stack : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, f => f
  | n+1, f => fun x => stack n f x + stack n f (x + π / 2^n)

theorem stack_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    stack (n+1) f x = stack n f x + stack n f (x + π / 2^n) := rfl

/-- First pair opposite vertices, then double the angle. -/
theorem stack_double (n : ℕ) (f : ℝ → ℝ) (θ : ℝ) :
    stack (n+1) f θ =
      stack n (fun x => f (x/2) + f (x/2 + π)) (2*θ) := by
  induction n generalizing θ with
  | zero => simp [stack]
  | succ n ih =>
    rw [stack_succ,ih,ih,stack_succ]
    rw [show 2*(θ + π/2^(n+1)) = 2*θ + π/2^n by rw [pow_succ]; ring]

theorem stack_add (n : ℕ) (f g : ℝ → ℝ) (θ : ℝ) :
    stack n (fun x => f x + g x) θ = stack n f θ + stack n g θ := by
  induction n generalizing θ with
  | zero => rfl
  | succ n ih => rw [stack_succ,ih,ih,stack_succ,stack_succ,add_add_add_comm]

variable {f g : ℝ → ℝ} {B C : ℝ}

theorem stack_periodic (hf : Function.Periodic f (2*π)) (n : ℕ) :
    Function.Periodic (stack n f) (2*π) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    intro x
    rw [stack_succ,stack_succ,ih x,add_right_comm x (2*π),ih]

theorem stack_measurable (hf : Measurable f) (n : ℕ) : Measurable (stack n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact ih.add (ih.comp (measurable_id.add_const _))

theorem stack_bound (hb : ∀ x, |f x| ≤ B) (n : ℕ) (x : ℝ) :
    |stack n f x| ≤ 2^n * B := by
  induction n generalizing x with
  | zero => simpa [stack] using hb x
  | succ n ih =>
    rw [stack]
    exact (abs_add_le _ _).trans ((add_le_add (ih x) (ih _)).trans_eq (by ring))

theorem stack_integrable (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (n : ℕ) :
    Integrable (stack n f) turn :=
  (integrable_const (2^n*B)).mono' (stack_measurable hf n).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (stack_bound hb n x))

theorem integral_stack (hp : Function.Periodic f (2*π)) (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ B) (n : ℕ) :
    (∫ θ, stack n f θ ∂turn) = 2^n * ∫ θ, f θ ∂turn := by
  induction n with
  | zero => simp [stack]
  | succ n ih =>
    let a := π / 2^n
    have hi : Integrable (fun x => stack n f (x+a)) turn :=
      (integrable_const (2^n*B)).mono'
        ((stack_measurable hf n).comp (measurable_id.add_const a)).aestronglyMeasurable
        (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (stack_bound hb n (x+a)))
    have he := integral_shift (stack_periodic hp n) (-a)
    simp only [sub_neg_eq_add] at he
    rw [stack,integral_add (stack_integrable hf hb n) hi,he,ih]
    ring

theorem mean_eq_of_stack (hp : Function.Periodic f (2*π)) (hq : Function.Periodic g (2*π))
    (hf : Measurable f) (hg : Measurable g) (hb : ∀ x, |f x| ≤ B) (hc : ∀ x, |g x| ≤ C)
    {A : ℝ} (h : ∀ n x, |stack n f x - stack n g x| ≤ A) : EqualMean f g := by
  refine ⟨stack_integrable hf hb 0,stack_integrable hg hc 0,?_⟩
  let d := (∫ θ, f θ ∂turn) - ∫ θ, g θ ∂turn
  have he (n : ℕ) : |d| ≤ (2*π*A) / 2^n := by
    have hi := (stack_integrable hf hb n).sub (stack_integrable hg hc n)
    have ht := (abs_integral_le_integral_abs (μ := turn)
        (f := fun θ => stack n f θ - stack n g θ)).trans
      (integral_mono hi.abs (integrable_const A) (h n))
    rw [turn_integral_const,integral_sub (stack_integrable hf hb n)
      (stack_integrable hg hc n),integral_stack hp hf hb,integral_stack hq hg hc,
      ← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^n)] at ht
    exact (le_div_iff₀' (by positivity)).mpr ht
  have hl : Tendsto (fun n : ℕ => (2*π*A) / 2^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hd := abs_nonpos_iff.mp (ge_of_tendsto hl (Eventually.of_forall he))
  exact congrArg (· / (2*π)) (sub_eq_zero.mp hd)

end UniqueCFT.Geometry.Cone.Angular
end
