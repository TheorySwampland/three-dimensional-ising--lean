module

public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectDerivative
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectCurve
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! Extend the interpolation to parameter zero by the limiting
velocity. The weighted tail bounds on a single piece yield the
same Lipschitz constant right up to that endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Pass

open Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {C q R δ t s : ℝ} {x : E} {U : ℕ → E → E} {V : E → E}

def closedCurve (q R : ℝ) (U : ℕ → E → E) (V : E → E) (t : ℝ) (x : E) :=
  if t = 0 then V x else curve q R U t x

@[simp] theorem closed_zero (q R : ℝ) (U : ℕ → E → E) (V : E → E) (x : E) :
    closedCurve q R U V 0 x = V x := ite_eq_left rfl

theorem closed_pos (ht : 0 < t) (q R : ℝ) (U : ℕ → E → E) (V : E → E) (x : E) :
    closedCurve q R U V t x = curve q R U t x := ite_eq_right ht.ne'

theorem curve_end (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (ht : t ∈ Ioc (0:ℝ) R)
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R)) :
    ‖V x-curve q R U t x‖ ≤ 2*δ/(1-q)*t := by
  obtain ⟨i,a,ha,_,_,he,hm⟩ := curve_piece hq hR ht U
  rw [hm,show V x-interpolate a (U i x) (U (i+1) x) =
    (1-a) • (V x-U i x)+a • (V x-U (i+1) x) by unfold interpolate; module]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul_of_nonneg (sub_nonneg.mpr ha.2),norm_smul_of_nonneg ha.1]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hlim i) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (hlim (i+1)) ha.1)).trans_eq ?_
  rw [he]
  ring

theorem closed_change (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R)
    (ht : t ∈ Icc (0:ℝ) R) (hs : s ∈ Icc (0:ℝ) R)
    (hm : ∀ i, ‖U (i+1) x-U i x‖ ≤ 2*(δ*(q^i*R)))
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R)) :
    ‖closedCurve q R U V t x-closedCurve q R U V s x‖ ≤ 2*δ/(1-q)*|t-s| := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,closed_zero,zero_sub,abs_neg,abs_of_nonneg hs.1]
    rcases hs.1.eq_or_lt with h'|h'
    · simp [← h']
    rw [closed_pos h']
    exact curve_end hq hR ⟨h',hs.2⟩ hlim
  rw [closed_pos h]
  rcases hs.1.eq_or_lt with h'|h'
  · rw [← h',closed_zero,sub_zero,abs_of_pos h,norm_sub_rev]
    exact curve_end hq hR ⟨h,ht.2⟩ hlim
  rw [closed_pos h']
  exact curve_change hq hR ⟨h,ht.2⟩ ⟨h',hs.2⟩ hm

theorem closed_move (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R)
    (ht : t ∈ Icc (0:ℝ) R) (hmove : ∀ i, ‖U i x-U 0 x‖ ≤ 2*δ/(1-q)*R)
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R)) :
    ‖closedCurve q R U V t x-U 0 x‖ ≤ 2*δ/(1-q)*R := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,closed_zero]
    simpa only [pow_zero,one_mul] using hlim 0
  rw [closed_pos h]
  exact curve_move hq hR ⟨h,ht.2⟩ U x hmove

theorem closed_derivative (hq : q ∈ Ioo (0:ℝ) 1) (hR : 0 < R) (hδ : 0 ≤ δ) (hC : 1 ≤ C)
    (V : E → E) (U : ℕ → E → E) (x : E) (ht : F x ∈ Icc (0:ℝ) R)
    (hF : ‖fderiv ℝ F x‖ ≤ 1)
    (hlim : ∀ i, ‖V x-U i x‖ ≤ (2*δ/(1-q))*(q^i*R))
    (hder : (-Real.log (F x)-C)*F x ≤ fderiv ℝ F x (V x))
    (hlog : 2*(C+2*δ/(1-q)/q) ≤ -Real.log R) :
    (-Real.log (F x)/2)*F x ≤ fderiv ℝ F x (closedCurve q R U V (F x) x) := by
  rcases ht.1.eq_or_lt with h|h
  · rw [← h,closed_zero,mul_zero]
    simpa only [← h,mul_zero] using hder
  rw [closed_pos h]
  exact curve_derivative hq hR hδ hC V U x ⟨h,ht.2⟩ hF hlim hder
    (hlog.trans (neg_le_neg (Real.log_le_log h ht.2)))

end UniqueCFT.Rigidity.Velocity.Pass
end
