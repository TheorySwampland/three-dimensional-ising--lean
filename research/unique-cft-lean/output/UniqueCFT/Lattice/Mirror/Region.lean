module

public import UniqueCFT.Lattice.Mirror.Connection
public import UniqueCFT.Lattice.Wiring.Patch

/-! Lattice patches and the open and closed halves of a box boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Filter Wiring IsingI.BoxHit

/-- A lattice patch in an ambient free box, including a single-site patch. -/
def patch (N : ℕ) (x : Site) (s : ℕ) : Finset ↥(box N) :=
  Finset.univ.filter fun v => latticeRadius (v.val - x) ≤ s

/-- Open half of the boundary. Only disagreement sites are needed here. -/
def upperShell (N : ℕ) (i : Fin 3) (r : ℕ) : Finset ↥(box N) :=
  Finset.univ.filter fun v => latticeRadius v.val = r ∧ 0 < v.val i

/-- Closed half of the boundary. The agreement sites include the mirror. -/
def frontShell (N : ℕ) (i : Fin 3) (r : ℕ) : Finset ↥(box N) :=
  Finset.univ.filter fun v => latticeRadius v.val = r ∧ 0 ≤ v.val i

variable {N r : ℕ} {i : Fin 3} {x : Site} {v : ↥(box N)}

@[simp] theorem mem_patch : v ∈ patch N x r ↔ latticeRadius (v.val - x) ≤ r := by
  simp [patch]

@[simp] theorem mem_upperShell :
    v ∈ upperShell N i r ↔ latticeRadius v.val = r ∧ 0 < v.val i := by
  simp [upperShell]

@[simp] theorem mem_frontShell :
    v ∈ frontShell N i r ↔ latticeRadius v.val = r ∧ 0 ≤ v.val i := by
  simp [frontShell]

/-- Uniform two-patch estimate on the open side. The additive error is
arbitrary once the endpoints and their patch radii are fixed. -/
def PatchBound (ν : CriticalState) (M : ℕ) (C : ℝ) : Prop :=
  ∀ (i : Fin 3) (x y : Site) (s t : ℕ), 0 < x i → 0 < y i →
    M * s ≤ (x i).toNat → M * t ≤ (y i).toNat →
    M * s + M * t ≤ latticeRadius (y - x) → 0 < latticeRadius (y - x) →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      disagree (foldedBox N i) (patch N x s) (patch N y t) ≤
        C / (patchScale ν s * patchScale ν t) *
          (spinCorrelation ν (y - x) - spinCorrelation ν (reflectSite i y - x)) + ε

end UniqueCFT.Mirror
end
