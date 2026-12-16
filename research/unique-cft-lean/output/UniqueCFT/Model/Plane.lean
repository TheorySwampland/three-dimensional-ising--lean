module

public import UniqueCFT.Model.Physical
public import UniqueCFT.Conformal.FiniteChain.GNS
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Lattice.Planar.Canonical

/-!
# The actual magnetic plane on the reconstructed Hilbert space

For each normalized weak limit the Euclidean plane germ and the
Wightman vacuum space are unitarily identified. The net below uses
only open windows. In particular it agrees for independent choices of
the spin coupling. Planar locality, rotations, translations, matrix
approximations and the circle cover property already hold on this net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Pulse Entropy.Planar
open Geometry.Wedge Geometry.Pulse Metric Set Filter
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw} {a : ℕ → ℝ}
    {R : WightmanFamily 2}

namespace GNS

variable (h : IsSubsequentialScalingLimit ν p a μ) (hR : IsWightmanReconstruction μ R)

def magneticPlane : Set ℂ → VonNeumannAlgebra (space R) :=
  represent (Wick.identification h hR).symm ∘ (canonical (ν := ν) h).openNet

theorem magneticPlane_eq (D : Records μ) :
    magneticPlane h hR = represent (Wick.identification h hR).symm ∘ D.openNet := by
  funext U
  change represent _ ((canonical (ν := ν) h).net (interior U)) =
    represent _ (D.net (interior U))
  rw [canonical_eq (ν := ν) h D]

theorem plane_local : PlanarLocal (magneticPlane h hR) :=
  represent_local _ ((canonical (ν := ν) h).openNet_local
    ((canonical (ν := ν) h).local_of_limit (ν := ν) h))

theorem plane_rigid : PlanarRigid (vacuum R) (magneticPlane h hR) := by
  have e := represent_rigid (Wick.identification h hR).symm
    ((canonical (ν := ν) h).openNet_rigid ((canonical (ν := ν) h).rigid_of_limit (ν := ν) h))
  rw [← Wick.identification_vacuum h hR, LinearIsometryEquiv.symm_apply_apply] at e
  exact e

theorem plane_cover (r : ℝ) : CircleCover (magneticPlane h hR) r :=
  represent_cover _ ((canonical (ν := ν) h).openNet_cover
    ((canonical (ν := ν) h).circleCover_of_limit (ν := ν) h r))

theorem plane_straight (r : ℝ) : StraightNet (vacuum R) (magneticPlane h hR) r :=
  (plane_local h hR).straight (vacuum_information R).unit (plane_rigid h hR) (plane_cover h hR r)

/-- To identify the entire open net it suffices to identify disks. -/
theorem plane_eq_of_disks {N : Net (space R)}
    (hd : ∀ z : ℂ, ∀ r : ℝ, 0 < r → N.alg (develop (ball z r)) = magneticPlane h hR (ball z r)) :
    planeNet N = magneticPlane h hR := by
  let D := canonical (ν := ν) h
  apply D.represent_planeNet_eq (ν := ν) h (Wick.identification h hR).symm
  intro z r hr
  rw [hd z r hr, magneticPlane_eq h hR D, Function.comp_apply, D.openNet_eq isOpen_ball]

end GNS

variable {α y x : ℝ} {t : ℕ → ℝ}

/-- The magnetic plane is defined already on the tangent selected by
the lattice entropy comparison, before any dilation hypothesis. -/
theorem exists_balanced_plane (ν : CriticalState) (p : NormalizationTest) (hα : 0 < α) :
    ∃ (t : ℕ → ℝ) (μ : FieldLaw) (y x : ℝ) (R : WightmanFamily 2)
      (h : BalancedTangent ν p α t μ y x) (hR : IsNonGaussianQuantumField μ R),
      ∀ r : ℝ, StraightNet (GNS.vacuum R) (GNS.magneticPlane h.field hR.reconstruction) r := by
  obtain ⟨t, μ, y, x, h⟩ := exists_balanced_tangent ν p hα
  obtain ⟨_, R, hR⟩ := h.quantum
  exact ⟨t, μ, y, x, R, h, hR, GNS.plane_straight h.field hR.reconstruction⟩

end UniqueCFT
end
