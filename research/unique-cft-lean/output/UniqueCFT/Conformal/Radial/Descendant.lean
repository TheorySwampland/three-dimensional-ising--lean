module

public import UniqueCFT.Conformal.Radial.InsertionLine
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! The directional derivative of a compressed insertion raises the
radial exponent by one. Differentiation commutes with insertion at every
interior point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {c : Point 2} {w : Space μ}

def descendant (d : ℝ) (v : Point 2) (w : Space μ) : Space μ :=
  deriv (fun s : ℝ => fieldAt hμ hs d w (s • v)) 0

theorem fieldAt_line_deriv (hw : Mode hcf.1 d w) (v : Point 2) :
    HasDerivAt (fun s : ℝ => fieldAt hμ hcf.1 d w (s • v)) (descendant hμ hcf.1 d v w) 0 :=
  ((fieldAt_line_smooth hμ hcf hw v).differentiableAt (by norm_num)).hasDerivAt

theorem small_line (v : Point 2) : ∀ᶠ s : ℝ in 𝓝 0, radius (s • v) < 1 := by
  have h : Continuous (fun s : ℝ => radius (s • v)) := by unfold radius; fun_prop
  exact (h.tendsto 0).eventually (gt_mem_nhds (by simp [radius_is_norm]))

private theorem rescale (hw : Mode hcf.1 d w) (v : Point 2) (b : ℝ) :
    HasDerivAt (fun s : ℝ => fieldAt hμ hcf.1 d w ((s*b) • v))
      (b • descendant hμ hcf.1 d v w) 0 := by
  have h : HasDerivAt (fun s : ℝ => s*b) b 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0:ℝ)).mul_const b
  exact (fieldAt_line_deriv hμ hcf hw v).scomp_of_eq 0 h (zero_mul b).symm

theorem descendant_mode (hw : Mode hcf.1 d w) (v : Point 2) :
    Mode hcf.1 (d+1) (descendant hμ hcf.1 d v w) := by
  intro t ht
  have hl := (S hcf.1 t).hasFDerivAt.comp_hasDerivAt 0 (fieldAt_line_deriv hμ hcf hw v)
  have hr := (rescale hμ hcf hw v (exp (-t))).const_smul (exp (-t*d))
  rw [smul_smul,← Real.exp_add,show -t*d + -t = -t*(d+1) by ring] at hr
  refine hl.unique (hr.congr_of_eventuallyEq ?_)
  filter_upwards [small_line v] with s hs
  rw [Function.comp_apply,fieldAt_scale hμ hcf hw hs ht,Pi.smul_apply,smul_smul,mul_comm (exp (-t)) s]

theorem fieldAt_derivative (hw : Mode hcf.1 d w) (hc : radius c < 1) (v : Point 2) :
    HasDerivAt (fun s : ℝ => fieldAt hμ hcf.1 d w (c + s • v))
      (fieldAt hμ hcf.1 (d+1) (descendant hμ hcf.1 d v w) c) 0 := by
  let r := 1-radius c
  have hr : 0 < r := sub_pos.mpr hc
  have hb : r + radius c ≤ 1 := (sub_add_cancel _ _).le
  let T := transmit hμ hcf.1 c r
  have hh := (T.hasFDerivAt.comp_hasDerivAt 0 (rescale hμ hcf hw v r⁻¹)).const_smul ((r^d)⁻¹)
  rw [map_smul,smul_smul,← mul_inv,← Real.rpow_add_one hr.ne'] at hh
  rw [fieldAt_eq hμ hcf (descendant_mode hμ hcf hw v) hr hb]
  apply hh.congr_of_eventuallyEq
  have ht : Tendsto (fun s : ℝ => s*r⁻¹) (𝓝 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0)).mul_const r⁻¹
  filter_upwards [ht.eventually (small_line v)] with s hs
  unfold T
  rw [Pi.smul_apply,Function.comp_apply,transmit_field hμ hcf hw hr hb hs,smul_smul r (s*r⁻¹),
    mul_comm s r⁻¹,mul_inv_cancel_left₀ hr.ne',inv_smul_smul₀ (Real.rpow_pos_of_pos hr d).ne']

end UniqueCFT.Radial
end
