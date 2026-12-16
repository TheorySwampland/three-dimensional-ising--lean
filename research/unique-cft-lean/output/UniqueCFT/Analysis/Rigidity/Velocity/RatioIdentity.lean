module

public import UniqueCFT.Analysis.Rigidity.Velocity.Angular
public import UniqueCFT.Analysis.Rigidity.Velocity.Ratio
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Adjoin the ratio of the lengths of two chords as a separate
analytic variable. At an exact ratio, the squared length identity
determines the derivative of the ratio without differentiating a norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Filter
open scoped Topology RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C c t k ε η : ℝ} {A B : X →L[ℝ] E} {R : X →L[ℝ] ℝ} {x v : X}

def identityTest (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) (x : X) : ℝ :=
  ‖A x‖^2 - (c+R x)*(c+R x)*‖B x‖^2

theorem identityTest_analytic (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) :
    AnalyticAt ℝ (identityTest A B R c) 0 ∧ identityTest A B R c 0 = 0 := by
  let L : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have ha (D : X →L[ℝ] E) : AnalyticAt ℝ (fun x => ‖D x‖^2) 0 := by
    rw [show (fun x => ‖D x‖^2) = fun x => L (D x) (D x)
      from funext fun x => (real_inner_self_eq_norm_sq (D x)).symm]
    exact (L.analyticAt_bilinear _).comp ((D.analyticAt _).prod (D.analyticAt _))
  have hr : AnalyticAt ℝ (fun x => c+R x) 0 := analyticAt_const.add (R.analyticAt _)
  exact ⟨(ha A).sub ((hr.mul hr).mul (ha B)),by simp [identityTest]⟩

theorem identityTest_derivative (A B : X →L[ℝ] E) (R : X →L[ℝ] ℝ) (c : ℝ) (x v : X) :
    fderiv ℝ (identityTest A B R c) x v =
      2*⟪A x,A v⟫ - ((c+R x)^2 * (2*⟪B x,B v⟫) + 2*(c+R x)*R v*‖B x‖^2) := by
  have hr : HasFDerivAt (fun z => c+R z) R x := R.hasFDerivAt.const_add c
  have hh := A.hasFDerivAt.norm_sq.sub ((hr.mul hr).mul B.hasFDerivAt.norm_sq)
  change fderiv ℝ ((fun z => ‖A z‖^2) -
    ((fun z => c+R z) * (fun z => c+R z)) * (fun z => ‖B z‖^2)) x v = _
  rw [hh.fderiv]
  simp only [Pi.mul_apply,sub_apply,add_apply,smul_apply,ContinuousLinearMap.comp_apply,
    (show ∀ y z : E, innerSL ℝ y z = ⟪y,z⟫ from fun _ _ => rfl),smul_eq_mul,two_smul]
  ring

theorem identityTest_rate (ht : 0 < t) (hd : 0 < ‖B x‖)
    (he : t * ‖B x‖ = ‖A x‖) (hc : c+R x = t)
    (hf : fderiv ℝ (identityTest A B R c) x v = 0) :
    (rate (A x) (A v)-rate (B x) (B v))*t = R v := by
  rw [identityTest_derivative,hc,← rate_mul,← rate_mul (B x),← he] at hf
  apply mul_left_cancel₀ (show 2*t*‖B x‖^2 ≠ 0 by positivity)
  linarith only [hf]

theorem identityTest_compare (hε : 0 < ε) (hn : safeRatio C ε η c t)
    (ht : scaleRatio ‖A x‖ ‖B x‖ = t) (hc : c+R x = t)
    (hr : ∃ k ∈ Icc (1:ℝ) C, R v = k*R x)
    (hf : ∃ k ∈ Icc (1:ℝ) C, fderiv ℝ (identityTest A B R c) x v = k*identityTest A B R c x) :
    comparable ε η ‖A x‖ ‖B x‖ (rate (A x) (A v)) (rate (B x) (B v)) := by
  intro he hl
  have ht' := (scaleRatio_pos he hl).trans_eq ht
  have hd := he.trans_le hl
  have hm : t*‖B x‖ = ‖A x‖ := by rw [← ht,scaleRatio_mul he hl]
  obtain ⟨k,hk,hv⟩ := hr
  obtain ⟨l,_,hl'⟩ := hf
  have hz : identityTest A B R c x = 0 := by rw [identityTest,hc,← hm]; ring
  rw [hz,mul_zero] at hl'
  exact compare_ratio hε he hl hk hm ht' hn (by
    rw [identityTest_rate ht' hd hm hc hl',hv,← hc,add_sub_cancel_left])

end UniqueCFT.Rigidity.Velocity
end
