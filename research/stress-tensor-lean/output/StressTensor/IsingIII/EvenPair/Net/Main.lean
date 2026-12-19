module

public import StressTensor.IsingIII.EvenPair.Net.Basic
public import StressTensor.IsingIII.RealTime.Separate.Geometry
public import UniqueCFT.Model.PlaneLocality

/-! The physical wedge and the plane records refer to the same magnetic
net after the change of field units and the swap of spatial coordinates.
Relative locality with the opposite wedge gives inclusion. Cyclicity
uses the full developed disk in the completed spacetime net. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Metric Set UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Entropy.Planar UniqueCFT.Entropy.PulseWord.Algebra
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (D : Records (Probe.law μ p))

open UniqueCFT.Geometry UniqueCFT.Modular.Bisognano
open StressTensor.IsingIII.RealTime

/-- On open windows the lattice and physical labels differ by the spatial swap. -/
theorem planeNet_physical {U : Set ℂ} (hu : IsOpen U) :
    planeNet M hμ D U = represent M.J.symm
      (GNS.physicalPlane hμ M.reconstruction (Wick.planeSwap ⁻¹' U)) := by
  have he : Wick.planeSwap ⁻¹' (Wick.planeSwap ⁻¹' U) = U := rfl
  rw [GNS.physicalPlane, he, GNS.magneticPlane_eq hμ M.reconstruction D,
    Function.comp_apply, D.openNet_eq hu, represent_trans]
  rfl

/-- An open planar set is local relative to the original spacetime algebra. -/
theorem planeNet_spacelike {U : Set ℂ} {O : Set (Point 2)} (hu : IsOpen U)
    (ho : IsOpen O) (hs : ∀ z ∈ U, ∀ x ∈ O, Minkowski.Spacelike (Coupling.planeLift z - x)) :
    planeNet M hμ D U ≤ (Edge.localAlg R O).commutant := by
  rw [planeNet_physical M hμ D hu, ← M.pull_localAlg O, represent_commutant]
  refine represent_mono M.J.symm ?_
  have he := GNS.plane_locality hμ M.reconstruction (Wick.planeSwap ⁻¹' U)
    (Diamond.nullFrame '' O) (hu.preimage Wick.continuous_planeSwap)
    (Diamond.nullFrame.isOpenMap _ ho)
  rw [ground_alg, magnetic, preimage_image_eq _ Diamond.nullFrame.injective] at he
  apply he
  rintro z hz _ ⟨x, hx, rfl⟩
  rw [← Wick.planeSwap_swap z, ← Wick.nullFrame_planeLift, Separate.null_spacelike]
  exact hs _ hz x hx

include M hμ in
theorem planeNet_wedge_duality (e : Circle) (b : Point 2) :
    (Edge.localAlg R (Schur.region e b)).commutant = Edge.localAlg R (Schur.opposite e b) := by
  have hm (U : Set (Point 2)) :
      Wedge.conjugate (GNS.translationUnitary R b * SpatialRotation.unitary R e)
        (Edge.localAlg R U) = Edge.localAlg R (Schur.motion e b '' U) := by
    rw [Wedge.conjugate_mul, SpatialRotation.physical_image, Edge.localAlg_translation,
      image_image]
    rfl
  rw [Schur.region, Schur.opposite, ← hm, ← hm, Wedge.conjugate_commutant]
  exact congrArg (Wedge.conjugate _) (M.wedge_duality hμ)

/-- Any open zero-time window contained in the wedge is localized in
its original magnetic algebra. -/
theorem planeNet_open_le_wedge {U : Set ℂ} {e : Circle} {b : Point 2} (hu : IsOpen U)
    (hs : Coupling.planeLift '' U ⊆ Schur.region e b) :
    planeNet M hμ D U ≤ Edge.localAlg R (Schur.region e b) := by
  have h := planeNet_spacelike M hμ D hu (Schur.open_opposite e b)
    (fun z hz _ hx => Separate.spacelike_of_wedge (hs (mem_image_of_mem _ hz)) hx)
  rwa [← planeNet_wedge_duality M hμ, VonNeumannAlgebra.commutant_commutant] at h

theorem planeNet_le_wedge {z : ℂ} {r : ℝ} {e : Circle} {b : Point 2}
    (hs : Coupling.planeLift '' closedBall z r ⊆ Schur.region e b) :
    planeNet M hμ D (ball z r) ≤ Edge.localAlg R (Schur.region e b) :=
  planeNet_open_le_wedge M hμ D isOpen_ball ((image_mono ball_subset_closedBall).trans hs)

/-- Disk cyclicity holds at every center, in the original magnetic units. -/
theorem planeNet_cyclic (z : ℂ) {r : ℝ} (hr : 0 < r) :
    Cyclic (planeNet M hμ D (ball z r)) (GNS.vacuum R) := by
  let V := Pulse.develop (ball (Wick.planeSwap z) r)
  have hv : V.Nonempty := by
    refine ⟨Pulse.plane (Wick.planeSwap z), ?_⟩
    change Wick.planeSwap z ∈ Pulse.plane ⁻¹' Pulse.develop (ball (Wick.planeSwap z) r)
    rw [Pulse.plane_develop]
    exact mem_ball_self hr
  have hc : Cyclic (GNS.physicalPlane hμ M.reconstruction (Wick.planeSwap ⁻¹' ball z r))
      (GNS.vacuum M.S) := by
    rw [show Wick.planeSwap ⁻¹' ball z r = ball (Wick.planeSwap z) r from
        Wick.swapPlane.preimage_ball z r,
      ← GNS.completed_disk hμ M.reconstruction (GNS.plane_locality hμ M.reconstruction)]
    exact (completedGround hμ M.reconstruction).cyclic V (Pulse.isOpen_develop isOpen_ball) hv
  rw [planeNet_physical M hμ D isOpen_ball]
  intro x
  obtain ⟨y, rfl⟩ := M.J.symm.surjective x
  refine closure_minimal ?_ (isClosed_closure.preimage M.J.symm.continuous) (hc y)
  rintro _ ⟨A, rfl⟩
  apply subset_closure
  refine ⟨⟨_, represent_mem M.J.symm A.property⟩, ?_⟩
  change M.J.symm (A.val (M.J (GNS.vacuum R))) = M.J.symm (A.val (GNS.vacuum M.S))
  rw [M.vacuum]

end StressTensor.IsingIII.EvenPair
end
