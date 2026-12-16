module

public import UniqueCFT.Lattice.ContactTransfer.Pair
public import UniqueCFT.Lattice.Isolated.Bound

/-! Disjoint compact closures provide one open buffer. The uniform
product bound for arbitrary moving exteriors then applies to the fixed
opposite window in every observation frame. -/

@[expose] public section
namespace UniqueCFT.ContactTransfer

open Entropy.Sweep StripWindow Filter Set QFTModel.Ising3D

theorem controlled_pair (ν : CriticalState) {U V : Set ℂ} {N : ℕ → ℝ}
    (hu : Window U) (hv : Window V) (hd : Disjoint (closure U) (closure V))
    (hN : Tendsto N atTop atTop) :
    ∃ C, ∀ ω, Controlled (fun n => pair (magnify (N n) U) (magnify (N n) V) ω) C := by
  have hi : closure U ⊆ (closure V)ᶜ := fun _ hz => disjoint_left.mp hd hz
  obtain ⟨C,h⟩ := Isolated.controlled ν hN hu isClosed_closure.isOpen_compl hi
  exact ⟨C,h (fun _ => V) (fun _ => hv)
    (fun _ => disjoint_left.mpr fun _ hz hw => hz (subset_closure hw))⟩

end UniqueCFT.ContactTransfer
