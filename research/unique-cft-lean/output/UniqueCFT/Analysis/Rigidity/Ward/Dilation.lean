module

public import UniqueCFT.Analysis.Rigidity.Ward.Slots
public import UniqueCFT.Analysis.Rigidity.Ward.Flow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-! Integrating the dilation part of the Ward identity along a real
ray. In the insertion slots the opposite logarithmic flow removes
the anomalous dimensions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config separation)
open Real (exp exp_pos)

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {D : E →L[ℝ] E} {K : Kernel ι E V} {x : Config ι}

theorem Joint.dilation (h : Joint K x) (hk : Holds Velocity.dilation D K x)
    (v : ι → E) :
    fderiv ℝ (Function.uncurry K) (x,v) (x,-(D ∘ v)) =
      -(3*(Fintype.card ι:ℝ)) • K x v := by
  have he : ((x,-(D ∘ v)) : Config ι × (ι → E)) =
      (Velocity.dilation.motion x,0) - (0,D ∘ v) := by simp
  rw [he,map_sub,h.deriv_motion hk,h.deriv_slots]
  simp only [drive,Velocity.dilation_scale,one_smul,slot,Function.comp_apply,
    Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  rw [mul_comm (Fintype.card ι:ℝ),neg_smul]
  abel

variable [Nontrivial ι] [CompleteSpace E]

theorem dilated_separated (hx : x ∈ (separation ι).region) (t : ℝ) :
    exp t • x ∈ (separation ι).region :=
  (mul_pos (exp_pos t) (show 0 < (separation ι).val x from hx)).trans_eq
    ((separation ι).scale _ (exp_pos t) x).symm

theorem dilation_curve (hk : WardLaw D K) (hs : ∀ y ∈ (separation ι).region, Joint K y)
    (hx : x ∈ (separation ι).region) (v : ι → E) (t : ℝ) :
    HasDerivAt (fun s => K (exp s • x) (flow D (-s) ∘ v))
      (-(3*(Fintype.card ι:ℝ)) • K (exp t • x) (flow D (-t) ∘ v)) t := by
  have hy := dilated_separated hx t
  have hv : HasDerivAt (fun s : ℝ => flow D (-s) ∘ v) (-(D ∘ (flow D (-t) ∘ v))) t := by
    refine hasDerivAt_pi.mpr fun i => ?_
    have hd := (flow_deriv' D (-t)).scomp t (hasDerivAt_id' t).neg
    have he := hd.clm_apply (hasDerivAt_const t (v i))
    rw [neg_one_smul,map_zero,add_zero] at he
    exact he
  have ht := ((Real.hasDerivAt_exp t).smul_const x).prodMk hv
  have hd := (hs _ hy).diff (flow D (-t) ∘ v)
  have he := hd.hasFDerivAt.comp_hasDerivAt t ht
  rw [(hs _ hy).dilation (hk _ hy Velocity.dilation)] at he
  exact he

theorem dilation_scale (hk : WardLaw D K) (hs : ∀ y ∈ (separation ι).region, Joint K y)
    (hx : x ∈ (separation ι).region) (v : ι → E) (t : ℝ) :
    K (exp t • x) v = exp (-(3*(Fintype.card ι:ℝ))*t) • K x (flow D t ∘ v) := by
  let c := 3*(Fintype.card ι:ℝ)
  let w := flow D t ∘ v
  let f (s : ℝ) := exp (c*s) • K (exp s • x) (flow D (-s) ∘ w)
  have hd (s : ℝ) : HasDerivAt f 0 s := by
    have he := (((hasDerivAt_id' s).const_mul c).exp).smul (dilation_curve hk hs hx w s)
    refine he.congr_deriv ?_
    rw [smul_smul,mul_one]
    unfold c
    rw [mul_neg,neg_smul,neg_add_cancel]
  have he := is_const_of_deriv_eq_zero (fun s => (hd s).differentiableAt)
    (fun s => (hd s).deriv) t 0
  have hv : flow D (-t) ∘ w = v := funext fun i => flow_cancel _ _ _
  have hw : flow D (-0) ∘ w = w := by ext i; simp
  unfold f at he
  rw [hv,hw,mul_zero,Real.exp_zero,one_smul,one_smul] at he
  rw [neg_mul,Real.exp_neg]
  exact (inv_smul_eq_iff₀ (exp_pos _).ne').mpr he.symm |>.symm

end UniqueCFT.Rigidity.Ward
end
