module

public import UniqueCFT.Lattice.Report.Arc.TaylorTerm
public import UniqueCFT.Analysis.Normal.JetCompose

/-! Taylor evaluation commutes with continuous linear changes of
variables. The scalar identities use only finite linearity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null
open scoped TensorProduct Classical

variable {A E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : Base A) (q : A ⊗[ℝ] E)

theorem taylor_comp (L : E →L[ℝ] F) {f : F → ℝ}
    (hf : AnalyticAt ℝ f (L (coefficient B.residue.toLinearMap q))) :
    taylor B q (f ∘ L) = taylor B (L.toLinearMap.baseChange A q) f := by
  simp only [taylor,term,directions,coefficient_baseChange,ContinuousLinearMap.coe_coe,
    NormalFamily.jet_compose L hf,Function.comp_apply]
  rfl

theorem taylor_smul (c : ℝ) {f : E → ℝ}
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => c • f x) = c • taylor B q f := by
  let L : ℝ →L[ℝ] ℝ := c • ContinuousLinearMap.id ℝ ℝ
  have hh (k : ℕ) (v : Fin k → E) :
      iteratedFDeriv ℝ k (fun x => c • f x) (coefficient B.residue.toLinearMap q) v =
        c * iteratedFDeriv ℝ k f (coefficient B.residue.toLinearMap q) v := by
    change iteratedFDeriv ℝ k (L ∘ f) _ _ = _
    rw [L.iteratedFDeriv_comp_left (show ContDiffAt ℝ k f _ from hf.contDiffAt) (i := k) le_rfl]
    rfl
  simp only [Jet.expansion,Jet.coeff,hh,Finset.smul_sum,mul_div_assoc,mul_smul]

theorem taylor_sub {f g : E → ℝ}
    (hf : AnalyticAt ℝ f (coefficient B.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (coefficient B.residue.toLinearMap q)) :
    taylor B q (fun x => f x - g x) = taylor B q f - taylor B q g := by
  have h := taylor_add B q (g := fun x => (-1:ℝ) • g x) hf (analyticAt_const (v := (-1:ℝ)) |>.smul hg)
  rw [taylor_smul B q (-1) hg] at h
  simpa only [neg_one_smul,sub_eq_add_neg] using h

end UniqueCFT.Report.Arc
end
