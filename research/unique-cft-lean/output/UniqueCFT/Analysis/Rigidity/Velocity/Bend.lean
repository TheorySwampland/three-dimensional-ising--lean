module

public import UniqueCFT.Analysis.Rigidity.Velocity.Reversal
public import UniqueCFT.Analysis.Rigidity.Velocity.Refine
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A bounded affine approximation to admissible velocities controls
the stress of a path. Its error is paid against the total variation
of the edge forces, with no dependence on the number of vertices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {p : ℕ → E} {l b a : ℕ → ℝ} {n : ℕ} {C k δ : ℝ}

def bend (p : ℕ → E) (l : ℕ → ℝ) (i : ℕ) : E :=
  (if i = 0 then 0 else l (i-1) • (p i-p (i-1))) - l i • (p (i+1)-p i)

variable [FiniteDimensional ℝ E]

theorem bend_sum (p V : ℕ → E) (hl : l n = 0) :
    (∑ i ∈ range (n+1), ⟪bend p l i,V i⟫) =
    ∑ i ∈ range n, l i * ⟪p (i+1)-p i,V (i+1)-V i⟫ := by
  simpa only [force,bend,Pi.zero_apply,zero_smul,add_zero,zero_mul,sum_const_zero] using
    force_sum (fun _ => 0) p 0 0 hl V

theorem bend_affine (p : ℕ → E) (hl : l n = 0) (k : ℝ) (u x : E) :
    (∑ i ∈ range (n+1), ⟪bend p l i,u+k • (p i-x)⟫) =
    k * ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 := by
  rw [bend_sum p (fun i => u+k • (p i-x)) hl,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [add_sub_add_left_eq_sub,← smul_sub,sub_sub_sub_cancel_right,
    real_inner_smul_right,real_inner_self_eq_norm_sq,mul_left_comm]

private theorem bend_bound (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (u x : E) (hk : 1 ≤ k) (V : ℕ → E)
    (he : ∀ i ≤ n, ‖(V i-u)-k • (p i-x)‖ ≤ δ) :
    (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2) ≤
    (∑ i ∈ range (n+1), ⟪bend p l i,V i⟫) + δ * ∑ i ∈ range (n+1), ‖bend p l i‖ := by
  refine (le_mul_of_one_le_left (sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _))
    hk).trans ?_
  rw [← bend_affine p hl k u x,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hh := (abs_real_inner_le_norm (bend p l i) _).trans
    (mul_le_mul_of_nonneg_left (he i (Nat.le_of_lt_succ (mem_range.mp hi))) (norm_nonneg _))
  rw [inner_sub_right,inner_sub_right] at hh
  rw [inner_add_right]
  linarith only [(abs_le.mp hh).1]

theorem bend_estimate (hl : l n = 0) (hℓ : ∀ i, 0 ≤ l i)
    (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (u x : E) (hk : 1 ≤ k) (V : ℕ → E)
    (hV : ∀ i ≤ n, V i ∈ body F C (p i))
    (he : ∀ i ≤ n, ‖(V i-u)-k • (p i-x)‖ ≤ δ) :
    tension p l a n ≤ C * defect F p l b a n + δ * ∑ i ∈ range (n+1), ‖bend p l i‖ := by
  have hh := bend_bound hl hℓ u x hk V he
  unfold tension defect
  refine (add_le_add_left hh _).trans ?_
  rw [add_right_comm]
  refine add_le_add_left ?_ _
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hn,hp,hf⟩ := hV i (Nat.le_of_lt_succ (mem_range.mp hi))
  have h := (real_inner_le_norm (force F p l b a i) (V i)).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  change ⟪bend p l i + b i • gradient F (p i) + a i • p i,V i⟫ ≤ _ at h
  rw [inner_add_left,inner_add_left,real_inner_smul_left,real_inner_smul_left,
    inner_gradient_left] at h
  linarith only [h,mul_le_mul_of_nonneg_left hp (ha i),mul_nonneg (hb i) hf]

end UniqueCFT.Rigidity.Velocity
end
