module

public import UniqueCFT.Analysis.Rigidity.Profile.Forward
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A local one-dimensional estimate from sampled values and one high
derivative. Descend through all lower derivatives using the forward
difference at the same leftmost node. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ → V} {p k : ℕ} {a h E D t R : ℝ}

def stencil (p : ℕ) : ℕ → ℝ
  | 0 => 1
  | j+1 => (2:ℝ)^p + ((p:ℝ)+1)*stencil p j

theorem stencil_pos (p j : ℕ) : 0 < stencil p j := by
  induction j with
  | zero => exact zero_lt_one
  | succ j ih => rw [stencil]; positivity

theorem iterated_at (hf : ContDiffAt ℝ ∞ f t) (k : ℕ) :
    HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k+1) f t) t := by
  have hh : ContDiffAt ℝ ∞ (iteratedDeriv k f) t := by
    induction k with
    | zero => rwa [iteratedDeriv_zero]
    | succ k ih =>
      rw [iteratedDeriv_succ]
      exact ih.derivWithin (by simp)
  rw [iteratedDeriv_succ]
  exact (hh.differentiableAt (by simp)).hasDerivAt

theorem derivative_variation (hh : 0 < h) (ht : t ∈ Icc 0 R)
    (hf : ∀ u ∈ Icc 0 R, ContDiffAt ℝ ∞ f u)
    (hu : ∀ u ∈ Icc 0 R, h^(k+1)*‖iteratedDeriv (k+1) f u‖ ≤ D)
    (hd : 0 ≤ D) (x : ℝ) (hx : x ∈ Icc 0 R) :
    ‖iteratedDeriv k f x - iteratedDeriv k f t‖ ≤ D/h^(k+1)*R := by
  have hb (u : ℝ) (hv : u ∈ Icc 0 R) : ‖iteratedDeriv (k+1) f u‖ ≤ D/h^(k+1) :=
    (le_div_iff₀' (by positivity)).mpr (hu u hv)
  refine (Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun u hv => (iterated_at (hf u hv) k).hasDerivWithinAt) hb
    (convex_Icc _ _) ht hx).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> linarith only [ht.1,ht.2,hx.1,hx.2]

theorem stencil_row (hh : 0 < h) (ha : a ∈ Icc 0 h) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 ((p+1:ℝ)*h), ContDiffAt ℝ ∞ f t)
    (hE : ∀ j : ℕ, j ≤ p → ‖f (a+j*h)‖ ≤ E)
    (hD : ∀ t ∈ Icc 0 ((p+1:ℝ)*h), ‖iteratedDeriv p f t‖ ≤ D)
    (j k : ℕ) (hk : k+j = p) (t : ℝ) (ht : t ∈ Icc 0 ((p+1:ℝ)*h)) :
    h^k*‖iteratedDeriv k f t‖ ≤ stencil p j*(E+h^p*D) := by
  induction j generalizing k t with
  | zero =>
    rw [Nat.add_zero] at hk
    subst k
    rw [stencil,one_mul]
    exact (mul_le_mul_of_nonneg_left (hD _ ht) (by positivity)).trans (le_add_of_nonneg_left he)
  | succ j ih =>
    have hk₀ : k ≤ p := by omega
    let A := stencil p j*(E+h^p*D)
    have hA : 0 ≤ A := mul_nonneg (stencil_pos _ _).le (by positivity)
    have h₁ (u) (hu : u ∈ Icc 0 ((p+1:ℝ)*h)) : h^(k+1)*‖iteratedDeriv (k+1) f u‖ ≤ A :=
      ih (k+1) (by omega) u hu
    have hk' : (k:ℝ) ≤ p := by exact_mod_cast hk₀
    have hk'' : a+k*h ≤ (p+1:ℝ)*h := by
      linarith only [ha.2,mul_le_mul_of_nonneg_right hk' hh.le]
    have hm := forward_compare hh.le ha.1 hk'' hf (derivative_variation hh ht hf h₁ hA)
    have h₂ : ‖forward h k f a‖ ≤ 2^p*E :=
      (forward_bound (fun j hj => hE j (hj.trans hk₀))).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hk₀) he)
    rw [norm_sub_rev,show h^k*(A/h^(k+1)*((p+1:ℝ)*h)) = ((p:ℝ)+1)*A by
      rw [pow_succ]
      field_simp] at hm
    rw [←norm_smul_of_nonneg (pow_nonneg hh.le _),stencil,add_mul]
    apply (norm_le_norm_sub_add _ (forward h k f a)).trans
    apply (add_le_add hm h₂).trans
    rw [add_comm]
    exact add_le_add (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (by positivity)) (by positivity)) (by unfold A; rw [mul_assoc])

theorem stencil_line (hh : 0 < h) (ha : a ∈ Icc 0 h) (he : 0 ≤ E) (hd : 0 ≤ D)
    (hf : ∀ t ∈ Icc 0 ((p+1:ℝ)*h), ContDiffAt ℝ ∞ f t)
    (hE : ∀ j : ℕ, j ≤ p → ‖f (a+j*h)‖ ≤ E)
    (hD : ∀ t ∈ Icc 0 ((p+1:ℝ)*h), ‖iteratedDeriv p f t‖ ≤ D) :
    ‖f 0‖ ≤ stencil p p*(E+h^p*D) := by
  simpa only [pow_zero,one_mul,iteratedDeriv_zero] using
    stencil_row hh ha he hd hf hE hD p 0 (zero_add _) 0
      (left_mem_Icc.mpr (by positivity))

end UniqueCFT.Rigidity.Profile
end
