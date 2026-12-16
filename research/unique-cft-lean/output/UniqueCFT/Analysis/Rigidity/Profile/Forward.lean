module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Mesh differences approximate a constant derivative whenever the
derivative varies little on the stencil. The proof works in a real
normed space and uses the mean value inequality at each order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open Set
open scoped ContDiff

variable {V : Type*} [NormedAddCommGroup V] {h x R C : ℝ} {p : ℕ} {f : ℝ → V}

def forward (h : ℝ) : ℕ → (ℝ → V) → ℝ → V
  | 0,f => f
  | p+1,f => fun x => forward h p f (x+h) - forward h p f x

theorem forward_bound (he : ∀ j : ℕ, j ≤ p → ‖f (x+j*h)‖ ≤ C) :
    ‖forward h p f x‖ ≤ 2^p*C := by
  induction p generalizing x with
  | zero => simpa only [forward,Nat.cast_zero,zero_mul,add_zero,pow_zero,one_mul] using he 0 le_rfl
  | succ p ih =>
    have h₁ := ih (x := x+h) fun j hj => by
      simpa only [Nat.cast_add,Nat.cast_one,add_mul,one_mul,←add_assoc,add_right_comm x h]
        using he (j+1) (Nat.succ_le_succ hj)
    have h₂ := ih (x := x) fun j hj => he j (Nat.le_succ_of_le hj)
    rw [forward,pow_succ]
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])

variable [NormedSpace ℝ V]

theorem forward_deriv {g : ℝ → V} (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hu : x + p*h ≤ R) (hd : ∀ t ∈ Icc (0:ℝ) R, HasDerivAt f (g t) t) :
    HasDerivAt (forward h p f) (forward h p g x) x := by
  induction p generalizing x with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at hu
    exact hd x ⟨hx,hu⟩
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    have h₁ := ih (add_nonneg hx hh) (by linarith only [hu])
    have h₂ := ih hx (by linarith only [hu,hh])
    exact (h₁.comp_add_const x h).sub h₂

theorem forward_compare {w : V} (hh : 0 ≤ h) (hx : 0 ≤ x)
    (hu : x + p*h ≤ R) (hf : ∀ t ∈ Icc (0:ℝ) R, ContDiffAt ℝ ∞ f t)
    (hd : ∀ t ∈ Icc (0:ℝ) R, ‖iteratedDeriv p f t - w‖ ≤ C) :
    ‖forward h p f x - h^p • w‖ ≤ h^p*C := by
  induction p generalizing x f with
  | zero =>
    rw [Nat.cast_zero,zero_mul,add_zero] at hu
    simpa only [forward,pow_zero,one_smul,one_mul,iteratedDeriv_zero] using hd x ⟨hx,hu⟩
  | succ p ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at hu
    rw [iteratedDeriv_succ'] at hd
    have hg (t : ℝ) (ht : t ∈ Icc 0 R) : ContDiffAt ℝ ∞ (deriv f) t :=
      (hf t ht).derivWithin (by simp)
    let F := fun t => forward h p f t - t • (h^p • w)
    let G := fun t => forward h p (deriv f) t - h^p • w
    have hv (t : ℝ) (ht : t ∈ Icc x (x+h)) :
        HasDerivWithinAt F (G t) (Icc x (x+h)) t := by
      have h₁ := forward_deriv (p := p) (R := R) hh (hx.trans ht.1)
        (by linarith only [hu,ht.2])
        (fun z hz => ((hf z hz).differentiableAt (by simp)).hasDerivAt)
      exact (h₁.sub (show HasDerivAt (fun t : ℝ => t • (h^p • w)) (h^p • w) t by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (h^p • w)))).hasDerivWithinAt
    have hm (t : ℝ) (ht : t ∈ Ico x (x+h)) : ‖G t‖ ≤ h^p*C :=
      ih (hx.trans ht.1) (by linarith only [hu,ht.2]) hg hd
    have he := norm_image_sub_le_of_norm_deriv_le_segment' hv hm (x+h)
      (right_mem_Icc.mpr (le_add_of_nonneg_right hh))
    unfold F at he
    rw [sub_sub_sub_comm,←sub_smul,add_sub_cancel_left,smul_smul,←pow_succ'] at he
    rw [forward]
    exact he.trans_eq (by ring)

end UniqueCFT.Rigidity.Profile
end
