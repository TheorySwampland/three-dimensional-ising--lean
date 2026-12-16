module

public import UniqueCFT.Lattice.Strip.Window.GermReadSide

/-! Small displacements of a sampled region preserve every fixed
exterior test separated from its closure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Mixed

open Entropy Filter Set QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def Near (a : ℕ → ℝ) (S : ℕ → Finset PlaneSite) (U : Set ℂ) :=
  ∀ W : Set ℂ, IsOpen W → closure U ⊆ W → Germ.Within a S W

namespace Near

variable {a : ℕ → ℝ} {S V : ℕ → Finset PlaneSite} {U W : Set ℂ}

theorem comp (h : Near a S U) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Near (a ∘ k) (S ∘ k) U :=
  fun Z ho hi => (h Z ho hi).comp hk

theorem mono (h : Near a S U) (hi : U ⊆ W) : Near a S W :=
  fun Z ho hz => h Z ho ((closure_mono hi).trans hz)

theorem fits (h : Near a S U) (ha : IsVanishingMesh a) (hv : Germ.Exhausts a V)
    {u : Option Planar.Patch} (hu : closure (Side.window u) ⊆ (closure U)ᶜ) :
    Side.Fits u ha (fun n => V n \ S n) := by
  have he : closure U ⊆ (closure (Side.window u))ᶜ := fun _ hz hw => hu hw hz
  exact Side.fits_of_disjoint u ha hv (h _ isClosed_closure.isOpen_compl he)
    (Set.disjoint_left.mpr fun _ hz hw => hw (subset_closure hz))

end Near
end UniqueCFT.StripWindow.Mixed
end
