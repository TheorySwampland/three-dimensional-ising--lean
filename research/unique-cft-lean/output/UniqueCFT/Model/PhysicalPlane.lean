module

public import UniqueCFT.Model.Plane
public import UniqueCFT.Conformal.Spectrum.SwapAction
public import UniqueCFT.Conformal.Spectrum.Record
public import UniqueCFT.Lattice.Planar.Dual

/-! Plane algebras in the complex coordinates of the spacetime net.
The two spatial coordinates are exchanged relative to the original
lattice labels. The exchange is implemented by a single vacuum-preserving
unitary, valid for every physical window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar
open Geometry.Wedge Geometry.Pulse Metric Set
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Spectrum

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hR : IsWightmanReconstruction μ R)

def physicalPlane (A : Set ℂ) : VonNeumannAlgebra (space R) :=
  magneticPlane hμ hR (Wick.planeSwap ⁻¹' A)

theorem physicalPlane_eq (D : Records μ) :
    physicalPlane hμ hR = represent (Wick.orientedPlane hμ hR) ∘ D.openNet := by
  funext A
  rw [physicalPlane,magneticPlane_eq hμ hR D,Function.comp_apply,Function.comp_apply,
    Wick.orientedPlane_net]

theorem physicalPlane_generated : Completion.Generated (physicalPlane hμ hR) := by
  rw [physicalPlane_eq hμ hR (canonical (ν := ν) hμ)]
  exact Completion.generated _ _ (ν := ν) hμ

theorem physicalPlane_dual : Completion.DiskDual (physicalPlane hμ hR) := by
  let D := canonical (ν := ν) hμ
  rw [physicalPlane_eq hμ hR D]
  exact Completion.diskDual D _ (fun u _ hA => D.dual (ν := ν) hμ u hA)

theorem physicalPlane_local : PlanarLocal (physicalPlane hμ hR) := by
  let D := canonical (ν := ν) hμ
  rw [physicalPlane_eq hμ hR D]
  exact represent_local _ (D.openNet_local (D.local_of_limit (ν := ν) hμ))

theorem physicalPlane_rigid : PlanarRigid (vacuum R) (physicalPlane hμ hR) := by
  let D := canonical (ν := ν) hμ
  rw [physicalPlane_eq hμ hR D,← Wick.orientedPlane_vacuum hμ hR]
  exact represent_rigid _ (D.openNet_rigid (D.rigid_of_limit (ν := ν) hμ))

theorem physicalPlane_cover (r : ℝ) : CircleCover (physicalPlane hμ hR) r := by
  let D := canonical (ν := ν) hμ
  rw [physicalPlane_eq hμ hR D]
  exact represent_cover _ (D.openNet_cover (D.circleCover_of_limit (ν := ν) hμ r))

theorem physicalPlane_straight (r : ℝ) :
    StraightNet (GNS.vacuum R) (physicalPlane hμ hR) r :=
  (physicalPlane_local hμ hR).straight (vacuum_information R).unit
    (physicalPlane_rigid hμ hR) (physicalPlane_cover hμ hR r)

theorem physicalPlane_eq_of_disks {N : Net (space R)}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r →
      N.alg (develop (ball z r)) = physicalPlane hμ hR (ball z r)) :
    planeNet N = physicalPlane hμ hR := by
  let D := canonical (ν := ν) hμ
  rw [physicalPlane_eq hμ hR D]
  apply D.represent_planeNet_eq (ν := ν) hμ (Wick.orientedPlane hμ hR)
  intro z r hr
  rw [hd z r hr,physicalPlane_eq hμ hR D,Function.comp_apply,D.openNet_eq isOpen_ball]

end UniqueCFT.GNS
end
