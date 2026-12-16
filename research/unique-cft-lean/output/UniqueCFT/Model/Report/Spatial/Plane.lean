module

public import UniqueCFT.Model.Report.Spatial.Sector
public import UniqueCFT.Model.Report.Spatial.Relabel
public import UniqueCFT.Model.Report.JetChart

/-! The domain for the restricted strong germ is a closed subspace.
The spin averaging in the raw realization is exactly the identity
on this domain, including at all infinitesimal orders. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open QFTModel.Ising3D Spatial Selection
open scoped Topology Classical

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {B : BlockMap P n w a D.slot D.parameter} {q₀ : Space P.menu.A}

namespace JetChart

variable (M : JetChart D B q₀) (G : MenuAction Cube.action P.menu)

def plane : Submodule ℝ M.E := (sector G w a).comap M.J.toLinearMap

instance plane_closed : IsClosed (M.plane G : Set M.E) :=
  (sector_closed G w a).preimage M.J.continuous

instance plane_complete : CompleteSpace (M.plane G) :=
  (M.plane_closed G).completeSpace_coe

theorem admissible (y : M.plane G) : Admissible G w a (M.J y) :=
  sector_admissible y.property

theorem fixed_plane (y : M.plane G) : M.rotate y = y := by
  apply M.faithful
  intro x
  rw [M.rotate_embed]
  exact (M.admissible G y).read_fixed x

def includePlane : M.plane G →L[ℝ] Space P.menu.A :=
  M.J.comp (M.plane G).subtypeL

theorem includePlane_injective : Function.Injective (M.includePlane G) :=
  fun _ _ he => Subtype.ext (M.injective he)

def part : Set (M.plane G) := Subtype.val ⁻¹' M.K

theorem part_compact : IsCompact (M.part G) :=
  (M.plane_closed G).isClosedEmbedding_subtypeVal.isCompact_preimage M.compact

theorem cover_part :
    B.domain ∩ (sector G w a : Set (Space P.menu.A)) ⊆ M.includePlane G '' M.part G := by
  intro u hu
  obtain ⟨v,hv,rfl⟩ := M.cover hu.1
  exact ⟨⟨v,hu.2⟩,hv,rfl⟩

end JetChart

variable {g : Gain P} {V : Set LawProfile} {x : LawProfile}
    {C : Chart P n w a D.slot g V}

theorem Physical.Spectral.admissible {R : Physical D C x} (h : R.Spectral)
    (G : MenuAction Cube.action P.menu) : Admissible G w a R.code :=
  admissible_of_state (C.block.source R.mem) (G.code_symmetric R h)

theorem Physical.Spectral.mem_plane {R : Physical D C x} (h : R.Spectral)
    (M : JetChart D (C.asBlock R.active) R.code) (G : MenuAction Cube.action P.menu) :
    M.x ∈ M.plane G := by
  change M.J M.x ∈ sector G w a
  rw [M.point]
  exact (h.admissible G).mem

end UniqueCFT.Report.Radial
end
