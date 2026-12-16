module

public import UniqueCFT.Analysis.Rigidity.Velocity.RatioIdentity
public import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Comparing arbitrary positive powers of the squared lengths. The
extra scalar variable records a bounded ratio even as both chords
shrink to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Power

open Set
open scoped RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C c t : ℝ} {A B : X →L[ℝ] E} {R : X →L[ℝ] ℝ} {x v : X} {m n : ℕ}

def size (n : ℕ) (u : E) := (‖u‖^2)^(n+1)

def slope (n : ℕ) (u w : E) := 2*((n:ℝ)+1)*rate u w

def test (m n : ℕ) (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) (x : X) : ℝ :=
  size m (A x) - (c+R x)*size n (B x)

theorem analytic (m n : ℕ) (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) :
    AnalyticAt ℝ (test m n A B R c) 0 ∧ test m n A B R c 0 = 0 := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have ha (D : X →L[ℝ] E) : AnalyticAt ℝ (fun x => ‖D x‖^2) 0 := by
    rw [show (fun x => ‖D x‖^2) = fun x => L (D x) (D x)
      from funext fun x => (real_inner_self_eq_norm_sq (D x)).symm]
    exact (L.analyticAt_bilinear _).comp ((D.analyticAt _).prod (D.analyticAt _))
  have hr : AnalyticAt ℝ (fun x => c+R x) 0 := analyticAt_const.add (R.analyticAt _)
  exact ⟨((ha A).pow (m+1)).sub (hr.mul ((ha B).pow (n+1))),by simp [test,size]⟩

theorem derivative_size (m : ℕ) (A : X →L[ℝ] E) (x v : X) :
    fderiv ℝ (fun z => size m (A z)) x v = slope m (A x) (A v) * size m (A x) := by
  unfold size slope
  rw [(A.hasFDerivAt.norm_sq.pow (m+1)).fderiv]
  simp only [Nat.add_sub_cancel,nsmul_eq_mul,Nat.cast_add,Nat.cast_one,smul_apply,
    add_apply,ContinuousLinearMap.comp_apply,smul_eq_mul,two_smul,
    (show ∀ y z : E, innerSL ℝ y z = ⟪y,z⟫ from fun _ _ => rfl)]
  rw [pow_succ _ m,← rate_mul]
  ring

theorem derivative_test (m n : ℕ) (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) (x v : X) :
    fderiv ℝ (test m n A B R c) x v =
      slope m (A x) (A v)*size m (A x) -
        ((c+R x)*(slope n (B x) (B v)*size n (B x)) + R v*size n (B x)) := by
  have hr : HasFDerivAt (fun z => c+R z) R x := R.hasFDerivAt.const_add c
  have ha (i : ℕ) (L : X →L[ℝ] E) :
      HasFDerivAt (fun z => size i (L z)) (fderiv ℝ (fun z => size i (L z)) x) x :=
    (L.hasFDerivAt.norm_sq.pow (i+1)).differentiableAt.hasFDerivAt
  have hh := (ha m A).sub (hr.mul (ha n B))
  change fderiv ℝ ((fun z => size m (A z)) -
    (fun z => c+R z) * (fun z => size n (B z))) x v = _
  rw [hh.fderiv]
  simp only [sub_apply,add_apply,smul_apply,smul_eq_mul,derivative_size]
  ring

theorem compare (ht : scaleRatio (size m (A x)) (size n (B x)) = t)
    (hc : c + R x = t) (hs : safeRatio C 1 1 c t)
    (hr : ∃ k ∈ Icc (1:ℝ) C, R v = k*R x)
    (hf : ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ (test m n A B R c) x v = k*test m n A B R c x)
    (he : 0 < size m (A x)) (hl : size m (A x) ≤ size n (B x)) :
    slope n (B x) (B v) ≤ slope m (A x) (A v) + 1 := by
  have hp := (scaleRatio_pos he hl).trans_eq ht
  have hd := he.trans_le hl
  have hm : t*size n (B x) = size m (A x) := by rw [← ht,scaleRatio_mul he hl]
  obtain ⟨k,hk,hv⟩ := hr
  obtain ⟨l,_,hl'⟩ := hf
  have hz : test m n A B R c x = 0 := by rw [test,hc,hm,sub_self]
  rw [hz,mul_zero,derivative_test,hc,← hm] at hl'
  refine (compare_ratio zero_lt_one he hl hk hm hp hs ?_).1
  rw [← hc,add_sub_cancel_left,← hv,hc]
  apply mul_right_cancel₀ hd.ne'
  linarith only [hl']

end UniqueCFT.Rigidity.Velocity.Power
end
