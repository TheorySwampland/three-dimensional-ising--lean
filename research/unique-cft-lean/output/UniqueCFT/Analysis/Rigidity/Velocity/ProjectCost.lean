module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectDescent
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Cauchy--Schwarz with the quadratic expenditure. The cutoff term
is the squared Euclidean distance between the two vectors of square
roots of the weights. No positive lower bound on a weight is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y z w : E} {p : List (Pass E)}

def variationSq : List (Pass E) → E → E → ℝ
  | [], _, _ => 0
  | a :: p, x, y => (√(a.weight y)-√(a.weight x))^2 + variationSq p x y

theorem variationSq_nonneg (p : List (Pass E)) (x y : E) : 0 ≤ variationSq p x y := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih => exact add_nonneg (sq_nonneg _) ih

private theorem toll_bound {a b r s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (|b-a| * min r s)^2 ≤ 2*((√b-√a)^2)*(a*r^2+b*s^2) := by
  have h₁ : (min r s)^2 ≤ r^2 := pow_le_pow_left₀ (le_min hr hs) (min_le_left _ _) _
  have h₂ : (min r s)^2 ≤ s^2 := pow_le_pow_left₀ (le_min hr hs) (min_le_right _ _) _
  have h₃ : (√b+√a)^2 ≤ 2*(a+b) := by
    linarith only [sq_nonneg (√b-√a),sq_sqrt ha,sq_sqrt hb]
  rw [mul_pow,sq_abs,show b-a = (√b-√a)*(√b+√a) by
    rw [mul_comm,← sq_sub_sq,sq_sqrt ha,sq_sqrt hb],mul_pow,mul_assoc]
  calc
    _ ≤ (√b-√a)^2 * (2*(a+b)*(min r s)^2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right h₃ (sq_nonneg _)) (sq_nonneg _)
    _ ≤ (√b-√a)^2 * (2*(a*r^2+b*s^2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      rw [mul_assoc,add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
        (mul_le_mul_of_nonneg_left h₂ hb)) (by norm_num)
    _ = _ := by ring

private theorem merge {u v a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : u^2 ≤ 2*a*c) (hv : v^2 ≤ 2*b*d) :
    (u+v)^2 ≤ 2*(a+b)*(c+d) := by
  have h : u*v ≤ a*d+b*c := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    exact (mul_le_mul hu hv (sq_nonneg _) (by positivity)).trans (by
      linarith only [sq_nonneg (a*d-b*c)])
  linarith only [h,hu,hv]

theorem cost_spend (p : List (Pass E)) (x y u v : E) :
    cost p x y u v ^ 2 ≤ 2*variationSq p x y*(spend p x u + spend p y v) := by
  induction p generalizing u v with
  | nil => simp [cost,variationSq,spend]
  | cons a p ih =>
    rw [variationSq,cost,spend,spend,add_add_add_comm (a.weight x * _)]
    exact merge (sq_nonneg _) (variationSq_nonneg _ _ _)
      (add_nonneg (mul_nonneg (a.bounds _).1 (sq_nonneg _))
        (mul_nonneg (a.bounds _).1 (sq_nonneg _)))
      (add_nonneg (spend_nonneg _ _ _) (spend_nonneg _ _ _))
      (toll_bound (r := a.residual x u) (s := a.residual y v) (a.bounds x).1
        (a.bounds y).1 (norm_nonneg _) (norm_nonneg _))
      (ih _ _)

theorem cost_sq_active (hx : active p x z) (hy : active p y w) (u v : E) :
    cost p x y u v ^ 2 ≤ 2*variationSq p x y*(‖u-z‖^2 + ‖v-w‖^2) :=
  (cost_spend p x y u v).trans (mul_le_mul_of_nonneg_left
    (add_le_add (spend_le hx u) (spend_le hy v))
    (mul_nonneg zero_le_two (variationSq_nonneg _ _ _)))

theorem cost_sq (hx : holds p x z) (hy : holds p y w) (u v : E) :
    cost p x y u v ^ 2 ≤ 2*variationSq p x y*(‖u-z‖^2 + ‖v-w‖^2) :=
  cost_sq_active (fun a ha _ => hx a ha) (fun a ha _ => hy a ha) u v

end UniqueCFT.Rigidity.Velocity.Pass
end
