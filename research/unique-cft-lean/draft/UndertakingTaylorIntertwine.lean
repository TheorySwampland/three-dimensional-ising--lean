module

public import UniqueCFT.Lattice.Report.Arc.TaylorTangent
public import UniqueCFT.Lattice.Report.Arc.TaylorIdentity

/-! A local intertwining by a continuous linear map survives both
Taylor evaluation and linearization over every finite algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Filter Null TensorProduct
open scoped TensorProduct Topology

variable {A E F : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (b : Base A) (q : A ⊗[ℝ] E) (L : E →L[ℝ] F)

theorem taylorValue_clm [CompleteSpace E] :
    taylorValue b q L = L.toLinearMap.baseChange A q := by
  have h := taylorValue_linear b q analyticAt_id L
  rwa [taylorValue_id,Function.comp_id] at h

theorem taylorTangent_clm :
    taylorTangent b q L = L.toLinearMap.baseChange A := by
  have he : fderiv ℝ L = fun _ => L := funext fun _ => L.hasFDerivAt.fderiv
  rw [taylorTangent,he,taylorValue_const,linearAction_pure,one_smul]

theorem taylorTangent_congr {f g : E → F}
    (he : f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)] g) :
    taylorTangent b q f = taylorTangent b q g := by
  rw [taylorTangent,taylorTangent,taylorValue_congr b q (he.fderiv (𝕜 := ℝ))]

variable [CompleteSpace E] [CompleteSpace F] {f : E → E} {g : F → F}
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (L (coefficient b.residue.toLinearMap q)))
    (he : L ∘ f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)] g ∘ L)

include hf hg he

theorem taylorValue_intertwine :
    taylorValue b (L.toLinearMap.baseChange A q) g =
      L.toLinearMap.baseChange A (taylorValue b q f) := by
  have h := taylorValue_congr b q he
  rw [taylorValue_linear b q hf,taylorValue_comp b q (L.analyticAt _) hg,
    taylorValue_clm] at h
  exact h.symm

theorem taylorMap_intertwine :
    (taylorMap b (L.toLinearMap.baseChange A q) g).comp (L.toLinearMap.baseChange A) =
      (L.toLinearMap.baseChange A).comp (taylorMap b q f) := by
  apply LinearMap.ext
  intro v
  have h := DFunLike.congr_fun (taylorTangent_congr b q he) v
  rw [taylorTangent_comp b q hf (L.analyticAt _),
    taylorTangent_comp b q (L.analyticAt _) hg,taylorValue_clm,
    taylorTangent_clm,taylorTangent_clm,taylorTangent_end,taylorTangent_end] at h
  exact h.symm

end UniqueCFT.Report.Arc
end
