module

public import UniqueCFT.Lattice.Report.Arc.TaylorTransport
public import UniqueCFT.Lattice.Report.Arc.Operator

/-! Naturality of the finite scalar extension under restriction of the
analytic germ, and under change of the finite coefficient algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A B E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Base A) (c : Base B) (q : A ⊗[ℝ] E)

theorem taylorTangent_congr {f g : E → F}
    (h : f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)] g) :
    taylorTangent b q f = taylorTangent b q g := by
  rw [taylorTangent,taylorTangent,taylorValue_congr b q (f := fderiv ℝ f) h.fderiv]

theorem taylorTangent_linear (L : E →L[ℝ] F) :
    taylorTangent b q L = L.toLinearMap.baseChange A := by
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [taylorTangent,he,taylorValue_const,linearAction_pure,one_smul]

variable [CompleteSpace F]

theorem taylorTangent_lower (D : Differential A B) {f : E → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q)) :
    D.lowerMap (taylorTangent b q f) =
      taylorTangent c (D.project.toLinearMap.rTensor E q) f := by
  have hf' : AnalyticAt ℝ f (coefficient c.residue.toLinearMap
      (D.project.toLinearMap.rTensor E q)) := by
    rwa [Jet.project_origin b q c D.project]
  apply LinearMap.ext
  intro y
  induction y using TensorProduct.inductionOn with
  | tmul a x =>
    have hd : AnalyticAt ℝ (fun u => fderiv ℝ f u x) (coefficient b.residue.toLinearMap q) :=
      ((ContinuousLinearMap.apply ℝ F x).analyticAt _).comp hf.fderiv
    rw [Differential.lowerMap_tmul,taylorTangent_one b q hf,
      taylorValue_project b c D.project q hd,tmul_eq_smul_one_tmul,map_smul,
      taylorTangent_one _ _ hf']
  | add x y hx hy => rw [map_add,map_add,hx,hy]

theorem taylorMap_intertwine [CompleteSpace E] (L : E →L[ℝ] F) {f : E → E} {g : F → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (L (coefficient b.residue.toLinearMap q)))
    (he : L ∘ f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)] g ∘ L) (y : A ⊗[ℝ] E) :
    L.toLinearMap.baseChange A (taylorMap b q f y) =
      taylorMap b (L.toLinearMap.baseChange A q) g (L.toLinearMap.baseChange A y) := by
  have ht := LinearMap.congr_fun (taylorTangent_congr b q he) y
  rw [taylorTangent_comp b q hf (L.analyticAt _),taylorTangent_comp b q (L.analyticAt _) hg,
    taylorTangent_linear,taylorTangent_linear,taylorTangent_end,taylorTangent_end] at ht
  have hl : taylorValue b q L = L.toLinearMap.baseChange A q := by
    simpa only [Function.comp_id,taylorValue_id] using taylorValue_linear b q analyticAt_id L
  rwa [hl] at ht

end UniqueCFT.Report.Arc
end
