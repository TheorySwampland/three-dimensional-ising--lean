module

public import UniqueCFT.Entropy.Kosaki.GermPrediction

/-! A bijective relabeling changes neither the finite predictor nor its
germ limit. This applies to ordinary and measured windows alike. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki

namespace Update

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem recordSpace_equiv {D F : Type*} [Fintype D] [Fintype F] [MeasurableSpace D]
    [MeasurableSpace F] [MeasurableSingletonClass D] [MeasurableSingletonClass F]
    {d : α → D} {f : α → F} (hd : Measurable d) (hf : Measurable f)
    (e : D ≃ F) (h : ∀ ω, e (d ω) = f ω) :
    recordSpace μ hd = recordSpace μ hf := by
  apply le_antisymm
  · rintro _ ⟨g, rfl⟩
    refine ⟨g ∘ e.symm, Lp.ext ?_⟩
    filter_upwards [recordMap_ae μ hf (g ∘ e.symm), recordMap_ae μ hd g] with ω h₁ h₂
    rw [h₁, h₂, Function.comp_apply, ← h, Equiv.symm_apply_apply]
  · rintro _ ⟨g, rfl⟩
    refine ⟨g ∘ e, Lp.ext ?_⟩
    filter_upwards [recordMap_ae μ hd (g ∘ e), recordMap_ae μ hf g] with ω h₁ h₂
    rw [h₁, h₂, Function.comp_apply, h]

theorem germLimit_congr {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : E →ₗᵢ[ℝ] H}
    {P : Submodule ℝ E} [P.HasOrthogonalProjection] {A B : ℕ → Submodule ℝ H}
    [∀ n, (A n).HasOrthogonalProjection] [∀ n, (B n).HasOrthogonalProjection]
    (h : A = B) (hg : GermLimit J P B) : GermLimit J P A := by
  subst A
  exact hg

end Update

end UniqueCFT.StripWindow
end
