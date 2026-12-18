module

public import StressTensor.RadialAnalytic.Semigroup
public import UniqueCFT.Conformal.Radial.Insertion
public import UniqueCFT.Conformal.Radial.LineGeometry
public import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Two operations preserving analyticity of a radial insertion:
a fixed embedding into a smaller ball and a parameter-dependent
positive-time radial contraction. -/

@[expose] public section
noncomputable section
namespace StressTensor.RadialAnalytic

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {w : Space μ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E → Point 2}

omit [NormedSpace ℝ E] in
theorem radius_near (hu : ContinuousAt u 0) (h : radius (u 0) < 1) :
    ∀ᶠ x in 𝓝 0, radius (u x) < 1 := by
  have hr : Continuous radius := by unfold radius; fun_prop
  exact (hr.continuousAt.comp hu).eventually (gt_mem_nhds h)

theorem embedded (hw : Mode hcf.1 d w)
    (hu : ContinuousAt u 0) (h : radius (u 0) < 1)
    (hf : AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (u x)) 0)
    {r : ℝ} {c : Point 2} (hr : 0 < r) (hc : r + radius c ≤ 1) :
    AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (c + r • u x)) 0 := by
  have ha : AnalyticAt ℝ (fun x => (r^d)⁻¹ •
      transmit hμ hcf.1 c r (fieldAt hμ hcf.1 d w (u x))) 0 :=
    (analyticAt_const (v := (r^d)⁻¹)).smul (((transmit hμ hcf.1 c r).analyticAt _).comp hf)
  apply ha.congr
  filter_upwards [radius_near hu h] with x hx
  rw [transmit_field hμ hcf hw hr hc hx,inv_smul_smul₀ (Real.rpow_pos_of_pos hr d).ne']

theorem scaled (hw : Mode hcf.1 d w)
    (hu : ContinuousAt u 0) (h : radius (u 0) < 1)
    (hf : AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (u x)) 0)
    {q : E → ℝ} (hq : AnalyticAt ℝ q 0) (hp : 0 < q 0) (hl : q 0 < 1) :
    AnalyticAt ℝ (fun x => fieldAt hμ hcf.1 d w (q x • u x)) 0 := by
  let τ : E → ℝ := fun x => -Real.log (q x)
  have hτ : AnalyticAt ℝ τ 0 := ((analyticAt_log hp).comp hq).neg
  have ht : 0 < τ 0 := neg_pos.mpr (Real.log_neg hp hl)
  have hs : AnalyticAt ℝ (fun x => S hcf.1 (τ x)) 0 :=
    (S_analytic hμ hcf ht).comp hτ
  have hb : AnalyticAt ℝ (fun x => Real.exp (-(τ x)*d)) 0 :=
    (analyticAt_rexp.comp (hτ.neg.mul (analyticAt_const (v := d))))
  have hc : AnalyticAt ℝ (fun x => S hcf.1 (τ x) (fieldAt hμ hcf.1 d w (u x))) 0 :=
    ((ContinuousLinearMap.id ℝ (Space μ →L[ℝ] Space μ)).analyticAt_bilinear _).comp₂ hs hf
  apply ((hb.inv (Real.exp_pos _).ne').fun_smul hc).congr
  filter_upwards [radius_near hu h,hq.continuousAt.eventually (lt_mem_nhds hp),
    hτ.continuousAt.eventually (lt_mem_nhds ht)] with x hx hxq hxt
  have he : Real.exp (-(τ x)) = q x := by
    rw [show -(τ x) = Real.log (q x) by unfold τ; rw [neg_neg], Real.exp_log hxq]
  rw [fieldAt_scale hμ hcf hw hx (le_of_lt hxt),he,Pi.inv_apply,
    inv_smul_smul₀ (Real.exp_pos _).ne']

end StressTensor.RadialAnalytic
end
