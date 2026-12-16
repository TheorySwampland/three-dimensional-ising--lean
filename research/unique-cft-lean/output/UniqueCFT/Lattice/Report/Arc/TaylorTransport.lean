module

public import UniqueCFT.Lattice.Report.Arc.TaylorTangent
public import UniqueCFT.Lattice.Report.Arc.TaylorDot
public import UniqueCFT.Lattice.Report.Null.TensorRapid

/-! Projection and differentiation of Banach-valued Taylor evaluation
between finite real algebras. A differential is allowed to decrease
the order of nilpotence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A B E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (b : Base A) (c : Base B) (π : A →ₐ[ℝ] B) (D : Differential A B)
    (q : A ⊗[ℝ] E) {f : E → F}

theorem taylorValue_project (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    π.toLinearMap.rTensor F (taylorValue b q f) =
      taylorValue c (π.toLinearMap.rTensor E q) f := by
  have hf' : AnalyticAt ℝ f (coefficient c.residue.toLinearMap (π.toLinearMap.rTensor E q)) := by
    rwa [Jet.project_origin b q c π]
  apply tensor_ext
  intro l L
  rw [coefficient_apply,taylorValue_read b q hf,taylorValue_read _ _ hf',LinearMap.comp_apply,
    AlgHom.toLinearMap_apply,taylor_project b c π q ((L.analyticAt _).comp hf)]

theorem taylorTangent_read (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (l : A →ₗ[ℝ] ℝ) (L : F →L[ℝ] ℝ) (v : A ⊗[ℝ] E) :
    L (coefficient l (taylorTangent b q f v)) =
      l (∑ i, Module.finBasis ℝ A i * taylor b q
        (fun u => fderiv ℝ (L ∘ f) u (directions v i))) := by
  conv_lhs => rw [← reassemble (Module.finBasis ℝ A) v]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  let y := directions v i
  have hd : AnalyticAt ℝ (fun u => fderiv ℝ f u y) (coefficient b.residue.toLinearMap q) :=
    ((ContinuousLinearMap.apply ℝ F y).analyticAt _).comp hf.fderiv
  have he : (fun u => fderiv ℝ (L ∘ f) u y) =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)]
      L ∘ (fun u => fderiv ℝ f u y) := by
    filter_upwards [hf.eventually_analyticAt] with u hu
    rw [fderiv_comp u L.differentiableAt hu.differentiableAt,L.hasFDerivAt.fderiv]
    rfl
  change L (coefficient l (taylorTangent b q f (Module.finBasis ℝ A i ⊗ₜ[ℝ] y))) =
    l (Module.finBasis ℝ A i * taylor b q (fun u => fderiv ℝ (L ∘ f) u y))
  rw [tmul_eq_smul_one_tmul,map_smul,coefficient_smul,taylorTangent_one b q hf,
    taylorValue_read b q hd,taylor_congr b q he]
  rfl

theorem taylorValue_dot (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    D.dot.rTensor F (taylorValue b q f) =
      taylorTangent c (D.project.toLinearMap.rTensor E q) f (D.dot.rTensor E q) := by
  have hf' : AnalyticAt ℝ f (coefficient c.residue.toLinearMap
      (D.project.toLinearMap.rTensor E q)) := by
    rwa [Jet.project_origin b q c D.project]
  apply tensor_ext
  intro l L
  rw [coefficient_apply,taylorValue_read b q hf,LinearMap.comp_apply,
    taylor_dot_apply b c D q ((L.analyticAt _).comp hf),taylorTangent_read _ _ hf']

end UniqueCFT.Report.Arc
end
