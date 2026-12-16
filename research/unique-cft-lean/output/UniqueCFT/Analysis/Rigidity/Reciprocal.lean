module

public import UniqueCFT.Analysis.Rigidity.Jacobian
public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Restriction of a physical pairing to the tangent of the exact
transverse slice. The identity term in the derivative of the
displacement cancels by symmetry. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Germ

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : E → E} {q : E} (M : Germ T q)

structure Reciprocal (B : M.Base → E →L[ℝ] E →L[ℝ] ℝ) : Prop where
  regular : ContDiffAt ℝ 1 B 0
  symmetric : ∀ᶠ x in 𝓝 (0:M.Base), ∀ v w : E, B x v w = B x w v
  positive : ∃ κ > (0:ℝ), ∀ w : M.Base, κ*‖w‖^2 ≤ B 0 w w
  defect : ∃ C : ℝ, ∀ᶠ x in 𝓝 (0:M.Base), ∀ v w : E,
    |B x v (fderiv ℝ T (M.lift x) w)-B x (fderiv ℝ T (M.lift x) v) w| ≤
      C*‖M.drift x‖*‖v‖*‖w‖

def pairing (B : M.Base → E →L[ℝ] E →L[ℝ] ℝ) (x : M.Base) :
    M.Base →L[ℝ] M.Base →L[ℝ] ℝ :=
  (((ContinuousLinearMap.compL ℝ M.Base E ℝ).flip (fderiv ℝ M.lift x)).comp
    (B x)).comp M.Base.subtypeL

variable {B : M.Base → E →L[ℝ] E →L[ℝ] ℝ}

theorem pairing_apply (x w u : M.Base) :
    M.pairing B x w u = B x w (fderiv ℝ M.lift x u) := rfl

omit [CompleteSpace E] in
private theorem pull_regular {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (i : U →L[ℝ] E) {J : U → U →L[ℝ] E} {B : U → E →L[ℝ] E →L[ℝ] ℝ}
    (hl : ContDiffAt ℝ 1 J 0) (hb : ContDiffAt ℝ 1 B 0) :
    ContDiffAt ℝ 1 (fun x =>
      (((ContinuousLinearMap.compL ℝ U E ℝ).flip (J x)).comp (B x)).comp i) 0 := by
  have h : ContDiffAt ℝ 1 (fun x => (ContinuousLinearMap.compL ℝ U E ℝ).flip (J x)) 0 :=
    contDiffAt_const.clm_apply hl
  exact (h.clm_comp hb).clm_comp contDiffAt_const

omit [CompleteSpace E] in
private theorem jac_bound {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {J : U → U →L[ℝ] E} (hj : ContDiffAt ℝ 1 J 0) :
    ∃ K > (0:ℝ), ∀ᶠ x in 𝓝 (0:U), ∀ z, ‖J x z‖ ≤ K*‖z‖ := by
  refine ⟨‖J 0‖+1,by positivity,?_⟩
  filter_upwards [hj.continuousAt.norm.eventually (eventually_lt_nhds (lt_add_one ‖J 0‖))]
    with x hx
  exact (J x).le_of_opNorm_le hx.le

theorem relative_of_slice (hB : M.Reciprocal B)
    (hl : ContDiffAt ℝ 1 (fderiv ℝ M.lift) 0)
    (hd : ContDiffAt ℝ 1 M.drift 0)
    (hj : ∀ᶠ x in 𝓝 (0:M.Base), ∀ u : M.Base,
      fderiv ℝ T (M.lift x) (fderiv ℝ M.lift x u) - fderiv ℝ M.lift x u =
        (fderiv ℝ M.drift x u : E)) :
    Relative (M.pairing B) M.drift := by
  refine ⟨pull_regular M.Base.subtypeL hl hB.regular,hd,M.drift_zero,M.drift_derivative.hasFDerivAt,?_,?_⟩
  · obtain ⟨κ,hκ,hp⟩ := hB.positive
    exact ⟨κ,hκ,fun w => by rw [M.pairing_apply,M.lift_derivative.hasFDerivAt.fderiv]; exact hp w⟩
  obtain ⟨C,hc⟩ := hB.defect
  obtain ⟨K,hK,hj'⟩ := jac_bound hl
  refine ⟨|C| * K*K,?_⟩
  filter_upwards [hc,hj,hB.symmetric,hj'] with x hcx hi hs hk
  intro a b
  let J := fderiv ℝ M.lift x
  let D := fderiv ℝ T (M.lift x)
  have he :
      M.pairing B x (fderiv ℝ M.drift x a) b - M.pairing B x (fderiv ℝ M.drift x b) a =
      B x (J b) (D (J a)) - B x (D (J b)) (J a) := by
    rw [M.pairing_apply,M.pairing_apply,← hi a,← hi b,map_sub,sub_apply,map_sub,sub_apply]
    change B x (D (J a)) (J b)-B x (J a) (J b) -
      (B x (D (J b)) (J a)-B x (J b) (J a)) = _
    rw [hs (D (J a)) (J b),hs (J a) (J b)]
    ring
  rw [he]
  refine (hcx (J b) (J a)).trans ?_
  calc
    C*‖M.drift x‖*‖J b‖*‖J a‖ ≤ |C| *‖M.drift x‖*(K*‖b‖)*(K*‖a‖) :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self C) (norm_nonneg _))
        (hk b) (norm_nonneg _) (by positivity)) (hk a) (norm_nonneg _) (by positivity)
    _ = _ := by ring

theorem relative (hT : AnalyticAt ℝ T q) (hB : M.Reciprocal B) :
    Relative (M.pairing B) M.drift := by
  have : FiniteDimensional ℝ M.Base := M.split.finite
  have : CompleteSpace M.Base := FiniteDimensional.completeSpace ℝ _
  exact M.relative_of_slice hB (M.analytic_lift hT).fderiv.contDiffAt
    (M.analytic_drift hT).contDiffAt (M.jacobian hT)

end UniqueCFT.Rigidity.Germ
end
