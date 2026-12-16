module

public import UniqueCFT.Lattice.Report.Arc.TaylorApply
public import UniqueCFT.Lattice.Report.Arc.TaylorIdentity
public import UniqueCFT.Analysis.Rigidity.SegmentDivision

/-! Functoriality of finite Taylor evaluation. Divide the outer germ
by its increment and use the product rule for a moving linear map.
Each division contributes one power of the augmentation ideal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open Null TensorProduct Filter
open scoped TensorProduct Classical Topology

variable {A E F G : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (b : Base A) (q : A ⊗[ℝ] E)
    {f : E → F} {g : F → G}

theorem taylorValue_split (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    {y : F} (hy : f (coefficient b.residue.toLinearMap q) = y)
    {T : F → F →L[ℝ] G} (hT : AnalyticAt ℝ T y)
    (he : ∀ᶠ z in 𝓝 y, g z = g y + T z (z-y)) :
    taylorValue b q (g ∘ f) =
      1 ⊗ₜ[ℝ] g y + linearAction (taylorValue b q (T ∘ f))
        (taylorValue b q f - 1 ⊗ₜ[ℝ] y) := by
  have hh := hT.comp_of_eq hf hy
  have hs : AnalyticAt ℝ (fun x => f x - y) (coefficient b.residue.toLinearMap q) :=
    hf.sub analyticAt_const
  have hg : g ∘ f =ᶠ[𝓝 (coefficient b.residue.toLinearMap q)]
      fun x => g y + (T ∘ f) x (f x - y) :=
    (show Tendsto f (𝓝 (coefficient b.residue.toLinearMap q)) (𝓝 y) from
      hy ▸ hf.continuousAt).eventually he
  rw [taylorValue_congr b q hg,taylorValue_add b q analyticAt_const (Jet.analytic_apply hh hs),
    taylorValue_const,taylorValue_apply b q hh hs,taylorValue_sub b q hf analyticAt_const,
    taylorValue_const]

set_option maxHeartbeats 800000 in
theorem taylorValue_comp_layer (k : ℕ)
    (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (f (coefficient b.residue.toLinearMap q))) :
    taylorValue b q (g ∘ f) - taylorValue b (taylorValue b q f) g ∈ b.layer _ k := by
  induction k generalizing G with
  | zero => rw [Base.layer_zero]; exact Submodule.mem_top
  | succ k ih =>
    obtain ⟨T,hT,he⟩ := Rigidity.segment_division hg
    have hs := taylorValue_split b (taylorValue b q f) analyticAt_id
      (taylorValue_residue b q f) hT he
    rw [Function.comp_id,Function.comp_id,taylorValue_id] at hs
    rw [taylorValue_split b q hf rfl hT he,hs,add_sub_add_left_eq_sub]
    have hv := residue_layer b (taylorValue b q f)
    rw [taylorValue_residue] at hv
    have hh := linearAction_layer b (ih (G := F →L[ℝ] G) (g := T) hT) hv
    rw [map_sub (linearAction : A ⊗[ℝ] (F →L[ℝ] G) →ₗ[A] A ⊗[ℝ] F →ₗ[A] A ⊗[ℝ] G),
      LinearMap.sub_apply] at hh
    exact hh

theorem taylorValue_comp (hf : AnalyticAt ℝ f (coefficient b.residue.toLinearMap q))
    (hg : AnalyticAt ℝ g (f (coefficient b.residue.toLinearMap q))) :
    taylorValue b q (g ∘ f) = taylorValue b (taylorValue b q f) g := by
  have h := taylorValue_comp_layer b q b.order hf hg
  rwa [Base.layer_order,Submodule.mem_bot,sub_eq_zero] at h

end UniqueCFT.Report.Arc
end
