module

public import UniqueCFT.Analysis.Rigidity.Ward.VectorField
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts

/-! Integration by parts for a compactly supported Banach-valued
test against the conformal velocity. Each coordinate contributes
its own diagonal entry of the linearized motion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem coordinate_boundary (f : Position → ℝ) (F : Position → V) (e : Position)
    (hf : ContDiff ℝ 1 f) (hF : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    let g := fun z => f z • fderiv ℝ F z e + fderiv ℝ f z e • F z
    Integrable g ∧ (∫ z, g z) = 0 := by
  have hd : Continuous (fun z => fderiv ℝ f z e) :=
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hD : Continuous (fun z => fderiv ℝ F z e) :=
    (hF.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h₁ : Integrable (fun z => fderiv ℝ f z e • F z) :=
    (hd.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_left
  have h₂ : Integrable (fun z => f z • fderiv ℝ F z e) :=
    (hf.continuous.smul hD).integrable_of_hasCompactSupport (hc.fderiv_apply ℝ e).smul_left
  have h₃ : Integrable (fun z => f z • F z) :=
    (hf.continuous.smul hF.continuous).integrable_of_hasCompactSupport hc.smul_left
  refine ⟨h₂.add h₁,?_⟩
  dsimp only
  rw [integral_add h₂ h₁,integral_smul_fderiv_eq_neg_fderiv_smul_of_integrable h₁ h₂ h₃
    (fun z _ => hf.differentiable one_ne_zero z) (fun z _ => hF.differentiable one_ne_zero z),neg_add_cancel]

theorem boundary_zero (Y : Velocity) (F : Position → V)
    (hf : ContDiff ℝ 1 F) (hc : HasCompactSupport F) :
    (∫ z, fderiv ℝ F z (Y.field z) + (3*Y.scale z) • F z) = 0 := by
  let f := fun (i : Fin 3) (z : Position) => Y.field z i
  let e := fun i : Fin 3 => (Pi.single i 1 : Position)
  let G := fun i z => f i z • fderiv ℝ F z (e i) + fderiv ℝ (f i) z (e i) • F z
  have hg (i) : Integrable (G i) ∧ (∫ z, G i z) = 0 :=
    coordinate_boundary (f i) F (e i) ((Y.smooth_component i).of_le (by simp)) hf hc
  have he (z : Position) : ∑ i, f i z • e i = Y.field z := by
    funext j
    simp [f,e,Finset.sum_apply,Pi.single_apply]
  have hu (z : Position) : fderiv ℝ F z (Y.field z) + (3*Y.scale z) • F z = ∑ i, G i z := by
    rw [←he z,map_sum,←Y.divergence z,Finset.sum_smul]
    simp only [G,f,e,Finset.sum_add_distrib,map_smul,Y.component_deriv]
  simp_rw [hu]
  rw [integral_finsetSum _ (fun i _ => (hg i).1)]
  exact Finset.sum_eq_zero fun i _ => (hg i).2

end UniqueCFT.Rigidity.Ward
end
