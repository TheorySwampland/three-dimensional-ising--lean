module

public import UniqueCFT.Analysis.Rigidity.Ward.Slots
public import UniqueCFT.Analysis.Rigidity.Ward.Generator
import Mathlib.Analysis.Calculus.FDeriv.Comp

/-! Transport the zero-generator Ward equation by a linear map on
the values and a fixed map on the slots. At order zero, the
coefficient algebra has no nilpotent part. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile Filter
open scoped Topology

variable {ι E F V W : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Kernel ι E V} {G : Kernel ι F W}

theorem WardLaw.pull_zero (h : WardLaw 0 G)
    (p : E → F) (hp : p 0 = 0) (q : W →L[ℝ] V)
    (he : ∀ x ∈ (separation ι).region, ∀ u, K x u = q (G x (p ∘ u))) :
    WardLaw 0 K := by
  intro x hx Y u
  have hs (i : ι) : p ∘ slot 0 u i = slot 0 (p ∘ u) i := by
    rw [slot,slot,Function.comp_update,zero_apply,zero_apply,hp]
  have hd : drive Y 0 K x u = q (drive Y 0 G x (p ∘ u)) := by
    simp only [drive,he x hx,hs,map_sum,map_smul,map_sub]
  have ht : Tendsto (fun t : ℝ => x + t • Y.motion x) (𝓝 0) (𝓝 x) :=
    (continuous_const.add (continuous_id.smul continuous_const)).tendsto' _ _ (by simp)
  rw [hd]
  exact (q.hasFDerivAt.comp_hasDerivAt 0 (h x hx Y (p ∘ u))).congr_of_eventuallyEq
    ((ht.eventually ((separation ι).region_open.mem_nhds hx)).mono fun _ hy => he _ hy u)

theorem generator_identity (t : ℝ) (m : ℕ) (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] : generator t m (1 : E →L[ℝ] E) = 0 := by
  simp [generator,logStep,primitive]

end UniqueCFT.Rigidity.Ward
end
