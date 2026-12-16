module

public import UniqueCFT.Lattice.Strip.Window.Eventual

/-! A local update in either copy. The empty choice leaves that
coordinate unchanged. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Likelihood QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

namespace Side

variable {a : ℕ → ℝ} (u : Option Planar.Patch)

def core : Set ℂ := u.elim ∅ Planar.Patch.core

theorem cover : Narrow.CurveCover (frontier (core u)) := by
  cases u with
  | none => simpa [core] using Narrow.CurveCover.empty
  | some u => exact u.core_cover

variable (ha : IsVanishingMesh a)

def sites (U : Finset PlaneSite) (n : ℕ) : Patch U :=
  u.elim (Patch.empty U) (fun w => Patch.fit w ha U n)

def Fits (U : ℕ → Finset PlaneSite) : Prop :=
  ∀ w : Planar.Patch, u = some w → ∀ᶠ n in atTop, w.windowSites ha n ⊆ U n

theorem read_core {U : ℕ → Finset PlaneSite} (h : Fits u ha U) :
    ∀ᶠ n in atTop, ∀ i, i ∈ (sites u ha (U n) n).sites ↔ planarPoint (a n) i ∈ core u := by
  cases u with
  | none => exact .of_forall fun _ _ => by simp [sites, core, Patch.empty]
  | some u =>
    filter_upwards [Patch.fit_sites u ha (h u rfl)] with n hn
    intro i
    change i ∈ (Patch.fit u ha (U n) n).sites ↔ planarPoint (a n) i ∈ u.core
    rw [← hn]
    exact u.mem_coreSites ha n i
end Side

end UniqueCFT.StripWindow
end
