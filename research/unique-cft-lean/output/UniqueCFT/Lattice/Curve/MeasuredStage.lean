module

public import UniqueCFT.Lattice.Curve.MeasuredNear
public import UniqueCFT.Lattice.Curve.MeasuredOuter
public import UniqueCFT.Lattice.Strip.Window.Mixed.Outer

/-! In the undisplaced frame the two quantum cores and the two
classical windows must be rotated by the same angle. The common
resolvent is independent of this choice of frame. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.ContactTransfer

open Entropy Entropy.Sweep Entropy.Sweep.Curve Filter Set
open Planar StripWindow.Mixed QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Coupling (globalGerm)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a N : ℕ → ℝ}
    {A L B R : Set ℂ} {u v : Planar.Patch}

theorem measured_stage (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Records μ)
    (hN : Tendsto N atTop atTop) (hmesh : ∀ᶠ n in atTop, a n = (N n)⁻¹)
    (hA : Window A) (hL : Window L) (hB : Window B) (hR : Window R)
    (hu : A ⊆ u.core) (hv : B ⊆ v.core)
    (hw : closure (A ∪ L) ⊆ u.window) (hy : closure (B ∪ R) ⊆ v.window)
    (hd : Disjoint (closure u.window) (closure v.window)) :
    MeasuredOuter ν N A L B R (vacuum globalGerm μ.toMeasure)
      (D.mixed u.core u.window) (D.mixed v.core v.window) := by
  intro ω hω h₁ h₂ hd' t ht
  obtain ⟨h₃,W,hW,hW',h₄⟩ := sampled_near_patch hN hmesh hω hA hL hu hw
  obtain ⟨h₅,Y,hY,hY',h₆⟩ := sampled_near_patch hN hmesh hω hB hR hv hy
  rw [← mixed_resolvent (ν := ν) hμ D ω.1 u.core u.window v.core v.window ht]
  exact StripWindow.Mixed.outer hμ D h₁ h₂ hd' hW hY hW' hY' (pulled_disjoint hd ω.1)
    h₃ h₅ h₄ h₆ t ht

end UniqueCFT.ContactTransfer
end
