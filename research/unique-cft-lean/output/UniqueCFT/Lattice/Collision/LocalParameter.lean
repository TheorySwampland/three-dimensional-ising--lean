module

public import UniqueCFT.Lattice.Collision.Local
public import UniqueCFT.Lattice.Overlap.Localized.Window

/-! Choose the collision constants and conditional moment bounds with
only local dose controls. The original global version follows from
the same auxiliary experiments. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Overlap

universe u

theorem local_parameter_exists (ν : CriticalState) {P : ℝ} (hP : 32 ≤ P) (C L : ℝ) :
    ∃ p : Parameter.{u} ν P C L, LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ := by
  refine parameter_exists_with.{u} ν hP C L
    (fun γ W c K δ => LocalWindows.{u} ν γ C W c K δ) ?_
  intro γ W hd hw
  obtain ⟨c, K, δ, hc, hK, hδ, hδ', hwin⟩ := DoseBound.local_windows.{u} hd C hw
  exact ⟨c, K, δ, hc, hK, hδ, hδ', LocalWindows.global hwin, hwin⟩

end UniqueCFT.Lattice.Collision
end
