module

public import UniqueCFT.Analysis.Modular.Truncation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Quadratic truncation error from a two-sided exponential bound

At cutoff height g times L, the exponential parameter is proportional
to L / g. The bound is uniform for L at least one.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Stencil

open MeasureTheory Filter Real

variable {M a C g L : ℝ}

private theorem cap_error (hM : 0 ≤ M) (x : ℝ) :
    |Modular.truncate M x - x| ≤ max 0 (|x| - M) := by
  unfold Modular.truncate
  rcases le_total x (-M) with hx | hx
  · rw [min_eq_left (by linarith), max_eq_left hx, abs_of_nonneg (sub_nonneg.mpr hx),
      abs_of_nonpos (by linarith : x ≤ 0)]
    exact le_max_of_le_right (by linarith)
  rcases le_total M x with hy | hy
  · rw [min_eq_right hy, max_eq_right (neg_le_self hM), abs_of_nonpos (sub_nonpos.mpr hy),
      abs_of_nonneg (hM.trans hy)]
    exact le_max_of_le_right (by linarith)
  rw [min_eq_left hy, max_eq_right hx, sub_self, abs_zero]
  exact le_max_left _ _

theorem truncate_sq_exp (hM : 0 ≤ M) (ha : 0 < a) (x : ℝ) :
    |Modular.truncate M x - x| ^ 2 ≤
      (2/a)^2 * exp (-(a*M)) * (exp (a*x) + exp (-a*x)) := by
  have he : max 0 (|x|-M) ≤ (2/a) * exp ((a/2) * (|x|-M)) := by
    apply max_le (by positivity)
    rw [div_mul_eq_mul_div, le_div_iff₀ ha]
    linarith only [add_one_le_exp ((a/2) * (|x|-M))]
  have hx : exp (a*|x|) ≤ exp (a*x) + exp (-a*x) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
      exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h, mul_neg, neg_mul]
    exact le_add_of_nonneg_left (exp_pos _).le
  refine (pow_le_pow_left₀ (abs_nonneg _) ((cap_error hM x).trans he) 2).trans ?_
  rw [mul_pow, sq (exp _), ← exp_add, show a/2*(|x|-M) + a/2*(|x|-M) =
    -(a*M) + a*|x| by ring, exp_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (by positivity)

private theorem exp_cost (hC : 0 < C) (hg : 0 < g) (hL : 1 ≤ L) :
    let a := L/(C^2*g)
    (2/a)^2 * exp (-(a*(g*L))) * (2 * exp ((a * (C*g))^2 / 2)) ≤
      (3 * C^2 * g * exp (-(1/(4*C^2)) * L^2))^2 := by
  intro a
  have hp : 0 < L := zero_lt_one.trans_le hL
  have ha : 2/a ≤ 2*C^2*g := by
    unfold a
    rw [div_div_eq_mul_div, div_le_iff₀ hp, ← mul_assoc]
    exact le_mul_of_one_le_right (by positivity) hL
  have he : -(a*(g*L)) + (a*(C*g))^2 / 2 =
      -(1/(4*C^2))*L^2 + -(1/(4*C^2))*L^2 := by
    unfold a
    field_simp
    ring
  have he' : exp (-(a*(g*L))) * exp ((a*(C*g))^2 / 2) =
      exp (-(1/(4*C^2))*L^2)^2 := by rw [← exp_add, he, exp_add, sq (exp _)]
  calc
    _ = (2/a)^2 * 2 * (exp (-(a*(g*L))) * exp ((a*(C*g))^2 / 2)) := by ring
    _ ≤ (2*C^2*g)^2 * 2 * exp (-(1/(4*C^2))*L^2)^2 := by
      rw [he']
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by unfold a; positivity) ha 2) two_pos.le)
        (sq_nonneg _)
    _ ≤ _ := by
      rw [mul_pow (3*C^2*g)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith only [sq_nonneg (C^2*g)]

theorem truncate_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    (hC : 0 < C) (hg : 0 < g) (hL : 1 ≤ L)
    (hb : ∀ s : ℝ, Integrable (fun ω => exp (s * X ω)) P ∧
      (∫ ω, exp (s * X ω) ∂P) ≤ exp ((s * (C*g))^2 / 2)) :
    (∫ ω, |Modular.truncate (g*L) (X ω) - X ω|^2 ∂P) ≤
      (3 * C^2 * g * exp (-(1/(4*C^2)) * L^2))^2 := by
  have hp : 0 < L := zero_lt_one.trans_le hL
  let a := L / (C^2*g)
  have ha : 0 < a := by unfold a; positivity
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (((hb a).1.add (hb (-a)).1).const_mul ((2/a)^2 * exp (-(a*(g*L)))))
    (Eventually.of_forall fun ω => truncate_sq_exp (mul_pos hg hp).le ha (X ω))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_const_mul, integral_add (hb a).1 (hb (-a)).1]
  refine (mul_le_mul_of_nonneg_left (add_le_add (hb a).2 (hb (-a)).2)
    (by positivity : 0 ≤ (2/a)^2 * exp (-(a*(g*L))))).trans ?_
  rw [neg_mul, neg_sq, ← two_mul]
  exact exp_cost hC hg hL

end UniqueCFT.Stencil
end
