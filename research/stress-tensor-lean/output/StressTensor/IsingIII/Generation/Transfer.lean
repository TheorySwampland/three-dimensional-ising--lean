module

public import StressTensor.IsingIII.Generation.Net
public import StressTensor.IsingIII.DoubleCone.Transfer.Graph

/-! A single magnetic chart transports the local stress algebra and
intertwines the orthogonal projection onto the global stress sector.
The argument only uses covariance on compact words and closed graphs. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField WightmanFamily)
open scoped Topology InnerProductSpace SchwartzMap
open UniqueCFT UniqueCFT.GNS.Spectrum
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {D : Source h p ha} {M : Unit.Model μ R p}
open UniqueCFT.Geometry.Wedge (conjugate mem_conjugate)
open UniqueCFT.Modular (complexOrbit)
open DoubleCone (Transfer TensorTest)

variable {O V : Set (Point 2)} (T : Transfer D M O V)
    {A B : GNS.space R →L[ℂ] GNS.space R}

theorem transfer_guard (hA : A ∈ guards (D.joint M) stressLabel O) :
    T.U.conjStarAlgEquiv A ∈ guards (D.joint M) stressLabel V := by
  refine ⟨(T.U.conjStarAlgEquiv.map_star' A).symm.trans
    (congrArg T.U.conjStarAlgEquiv hA.1.star_eq), fun Y => ?_⟩
  obtain ⟨X, rfl⟩ := T.tensor.surjective Y
  have hx := hA.2 X
  rw [tensorOp_eq] at hx ⊢
  exact (T.tensor_graph X).preserve hx

theorem transfer_mem (hB : B ∈ net D M O) : T.U.conjStarAlgEquiv B ∈ net D M V := by
  apply (mem_algebra _ _).mpr
  intro A hA
  have he := (mem_algebra _ _).mp hB _ (transfer_guard T.symm hA)
  change T.U.conjStarAlgEquiv.symm A * B = B * T.U.conjStarAlgEquiv.symm A at he
  have ht := congrArg T.U.conjStarAlgEquiv he
  rwa [map_mul, map_mul, StarAlgEquiv.apply_symm_apply] at ht

theorem transfer_net : conjugate T.U (net D M O) = net D M V := by
  apply VonNeumannAlgebra.ext
  intro B
  rw [mem_conjugate]
  constructor
  · intro hB
    simpa only [StarAlgEquiv.apply_symm_apply] using transfer_mem T hB
  · intro hB
    exact transfer_mem T.symm hB

theorem transfer_space {x : GNS.space R} (hx : x ∈ space (D.joint M) stressLabel) :
    T.U x ∈ space (D.joint M) stressLabel := by
  rw [← orbit_eq D M T.openSource T.source] at hx
  rw [← orbit_eq D M T.openTarget T.target]
  refine closure_minimal ?_
    ((complexOrbit (net D M V) (GNS.vacuum R)).isClosed_topologicalClosure.preimage
      T.U.continuous) hx
  rintro _ ⟨A, hA, rfl⟩
  change T.U (A (GNS.vacuum R)) ∈
    (complexOrbit (net D M V) (GNS.vacuum R)).topologicalClosure
  apply Submodule.le_topologicalClosure
  refine ⟨_, transfer_mem T hA, ?_⟩
  change T.U (A (T.U.symm (GNS.vacuum R))) = _
  rw [T.U.symm_apply_eq.mpr T.vacuum.symm]

theorem transfer_projection (x : GNS.space R) :
    P D M (T.U x) = T.U (P D M x) := by
  let _ : CompleteSpace (space (D.joint M) stressLabel) := (space_closed _ _).completeSpace_coe
  apply Submodule.eq_starProjection_of_mem_orthogonal
    (transfer_space T (projection_mem _ _ _))
  rw [← map_sub]
  apply (Submodule.mem_orthogonal _ _).mpr
  intro y hy
  rw [← T.U.symm.inner_map_map, T.U.symm_apply_apply]
  exact (Submodule.mem_orthogonal _ _).mp (projection_sub (D.joint M) stressLabel x) _
    (transfer_space T.symm hy)

end StressTensor.IsingIII.Generation
end
