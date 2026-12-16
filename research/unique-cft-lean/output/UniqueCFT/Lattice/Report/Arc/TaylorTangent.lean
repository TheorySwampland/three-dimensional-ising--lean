module

public import UniqueCFT.Lattice.Report.Arc.TaylorChain

/-! The derivative of a map between different Banach spaces, evaluated
in the finite algebra. The ordinary chain rule holds on all tensors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A E F G : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (b : Base A) (q : A ⊗[ℝ] E)

def taylorTangent (f : E → F) : A ⊗[ℝ] E →ₗ[A] A ⊗[ℝ] F :=
  linearAction (taylorValue b q (fderiv ℝ f))

theorem taylorTangent_end (f : E → E) :
    taylorTangent b q f = taylorMap b q f := (taylorMap_eq b q f).symm

variable [CompleteSpace F] {f : E → F}

theorem taylorTangent_one (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) (h : E) :
    taylorTangent b q f (1 ⊗ₜ[ℝ] h) = taylorValue b q (fun x => fderiv ℝ f x h) := by
  rw [taylorTangent,linearAction_at,← taylorValue_linear b q hf.fderiv]
  rfl

theorem taylorTangent_residue (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (v : A ⊗[ℝ] E) :
    coefficient b.residue.toLinearMap (taylorTangent b q f v) =
      fderiv ℝ f (coefficient b.residue.toLinearMap q) (coefficient b.residue.toLinearMap v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    rw [tmul_eq_smul_one_tmul,map_smul,residue_smul,taylorTangent_one b q hf,
      taylorValue_residue,residue_smul,coefficient_tmul,AlgHom.toLinearMap_apply,map_one,one_smul,
      map_smul]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem taylorTangent_comp [CompleteSpace G] {g : F → G}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (f (coefficient b.residue.toLinearMap q))) (v : A ⊗[ℝ] E) :
    taylorTangent b q (g ∘ f) v =
      taylorTangent b (taylorValue b q f) g (taylorTangent b q f v) := by
  induction v using TensorProduct.inductionOn with
  | tmul a x =>
    have hd : AnalyticAt ℝ (fun y => fderiv ℝ f y x) (coefficient b.residue.toLinearMap q) :=
      ((ContinuousLinearMap.apply ℝ F x).analyticAt _).comp hf.fderiv
    have he : (fun y => fderiv ℝ (g ∘ f) y x) =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)]
        fun y => (fderiv ℝ g ∘ f) y (fderiv ℝ f y x) := by
      filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually hg.eventually_analyticAt]
        with y hy hy'
      rw [fderiv_comp y hy'.differentiableAt hy.differentiableAt]
      rfl
    rw [tmul_eq_smul_one_tmul,map_smul,map_smul,map_smul,
      taylorTangent_one b q (hg.comp hf),taylorTangent_one b q hf,
      taylorValue_congr b q he,taylorValue_apply b q (hg.fderiv.comp hf) hd,
      taylorValue_comp b q hf hg.fderiv]
    rfl
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy]

end UniqueCFT.Report.Arc
end
