module

public import UniqueCFT.Lattice.Strip.Window.Interior.Actual
import Mathlib.Tactic.Linarith

/-! The inner variational comparison for the translated and rotated
panel samples, at every frame whose origin belongs to the grid cell. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Interior

open Entropy Entropy.Sweep Planar Filter QFTModel.Ising3D
open Coupling (globalGerm)

variable {ν : CriticalState} {norm : NormalizationTest} {a K : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν norm a μ) (D : Records μ)
    (hK : Tendsto K atTop atTop) (ha : ∀ᶠ n in atTop, a n = (K n)⁻¹)

theorem panel_disjoint (p : Panels) (α : Circle) :
    Disjoint (p.left α) (p.right α) := by
  refine Set.disjoint_left.mpr fun z h₁ h₂ => ?_
  have hu : (rotation α z).im < 1 * p.y := h₁.2.1
  have hl : 1 * (p.y + p.gap) < (rotation α z).im := h₂.1
  linarith only [hu,hl,p.gap_pos]

include r hK ha

theorem panel (ω : Circle × ℂ) (hω : ω.2 ∈ Sweep.cell) {p q : Panels} (h : p.Inside q) :
    Recovers (fun n => q.sample ω (K n)) (vacuum globalGerm μ.toMeasure)
      (D.net (p.left ω.1)) (D.net (p.right ω.1)) := by
  obtain ⟨_,_,hu,hw⟩ := h.sampled hK ha hω
  exact recovers r D _ (panel_disjoint p ω.1) hu hw

theorem trials (ho : ∀ (ω : Circle × ℂ), ω.2 ∈ Sweep.cell → ∀ {p q : Panels}, p.Inside q →
    Locates (fun n => p.sample ω (K n)) (vacuum globalGerm μ.toMeasure)
      (D.net (q.left ω.1)) (D.net (q.right ω.1))) :
    Trials (vacuum globalGerm μ.toMeasure) D.net K :=
  ⟨norm_vacuum _ _,fun ω hω _ _ h => panel r D hK ha ω hω h,ho⟩

end UniqueCFT.StripWindow.Interior
end
