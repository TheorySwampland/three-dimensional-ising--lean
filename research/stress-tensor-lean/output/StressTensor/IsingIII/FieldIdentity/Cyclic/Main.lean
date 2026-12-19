module

public import StressTensor.IsingIII.RealTime.Schur.Wedge
import Mathlib.Tactic.Linarith

/-! # Cyclicity and compact containment for the physical magnetic wedges -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.FieldIdentity

open UniqueCFT UniqueCFT.GNS.Spectrum UniqueCFT.Modular.Bisognano
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

/-- The opposite open wedge gives the full vacuum orbit of the commutant
of the specified physical magnetic wedge. -/
theorem wedge_cyclic (h : IsMagneticCFTLimit ν z μ R Δ) (e : Circle) (b : Point 2) :
    Dense {x : GNS.space R | ∃ Y : GNS.space R →L[ℂ] GNS.space R,
      Y ∈ (Edge.localAlg R (RealTime.Schur.region e b)).commutant ∧ x = Y (GNS.vacuum R)} := by
  rw [RealTime.Schur.duality h e b]
  obtain ⟨E, hE⟩ := reconstruction_pair h.2.1.reconstruction
  have hn : (Geometry.Wedge.opposite 0).Nonempty := by
    obtain ⟨p, hp⟩ := Geometry.Wedge.Allowed.zero.nonempty
    refine ⟨Geometry.Wedge.reflect p, ?_⟩
    change Geometry.Wedge.reflect (Geometry.Wedge.reflect p) ∈ Geometry.Wedge.region (-0)
    simpa [Geometry.Wedge.reflect] using hp
  have ho : (RealTime.Schur.opposite e b).Nonempty :=
    (hn.preimage Diamond.nullFrame.surjective).image (RealTime.Schur.motion e b)
  have hc := cyclic_localAlg hE (RealTime.Schur.open_opposite e b) ho
  intro x
  refine closure_mono ?_ (hc x)
  rintro _ ⟨Y, rfl⟩
  exact ⟨Y.val, Y.property, rfl⟩

/-- A translation of a fixed wedge suffices for any compact set,
including the empty set. -/
theorem wedge_contains {K : Set (Point 2)} (hK : IsCompact K) :
    ∃ (e : Circle) (b : Point 2), K ⊆ RealTime.Schur.region e b := by
  let T := SpatialRotation.physical 1
  have hc : Continuous (fun x => |T.symm x 0| - T.symm x 1) :=
    ((continuous_apply 0).comp T.symm.continuous).abs.sub
      ((continuous_apply 1).comp T.symm.continuous)
  obtain ⟨C, hC⟩ := (hK.image hc).bddAbove
  let a : Point 2 := Pi.single 1 (C + 1)
  refine ⟨1, -(T a), ?_⟩
  intro x hx
  refine ⟨T.symm x + a, wedge_mem.mpr ?_, ?_⟩
  · have h : |T.symm x 0| - T.symm x 1 ≤ C := hC ⟨x, hx, rfl⟩
    simp only [GNS.rightWedge, Pi.add_apply, a, Pi.single_eq_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Pi.single_eq_same, add_zero]
    linarith
  change T (T.symm x + a) + -(T a) = x
  rw [map_add, T.apply_symm_apply, add_neg_cancel_right]

end StressTensor.IsingIII.FieldIdentity
