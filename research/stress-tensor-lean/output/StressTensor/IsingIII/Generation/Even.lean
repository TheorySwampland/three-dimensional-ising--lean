module

public import StressTensor.IsingIII.Generation.Net
public import StressTensor.IsingIII.Generation.Wedge.Cuts
public import StressTensor.IsingIII.Generation.Product.Main
public import StressTensor.IsingIII.Generation.Anchor.Main
public import StressTensor.IsingIII.Generation.Readout.Main
public import StressTensor.IsingIII.Generation.Parity.Stress
public import StressTensor.IsingIII.PlanePair.Main
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation.Definition

/-! A single pair of separated plane windows is enough to start
the reduction argument. The result uses the true multiplication graph
and the real-time translates of bounded odd cuts. -/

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
    (D : Source h p ha) (M : Unit.Model μ R p)
open UniqueCFT.Diamond.Domain.Magnetic
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (IsSpinFlip GeneratesEvenSpace)

/-- Compression on the original magnetic space is nontrivial on
each pair of distinct plane points. -/
theorem P_nonzero {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (F : Plane.Profile) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) :
    EvenPair.Nonzero M (tangent h p ha) F (P D M) :=
  Readout.nonzero D M F hℓ hT (fun f => P_heat_stress D M 0 0 f zero_le_one)

/-- A common opposite wedge provides bounded operators approximating
the sector and commuting with both families of magnetic cuts. -/
theorem P_dense (u v : Plane.trials) :
    Product.CommutantDense M (tangent h p ha) (P D M) u v := by
  obtain ⟨e,b,hu,hv⟩ := Wedge.cuts h M (tangent h p ha) u v
  intro x hx
  have hh := (projection_iff _ _).mp hx
  rw [← orbit_eq D M (Separate.open_region e b) (Wedge.region_nonempty e b)] at hh
  refine closure_mono ?_ hh
  rintro _ ⟨A,hA,rfl⟩
  have hA' := net_le D M e b hA
  exact ⟨A, P_commute D M hA, fun n => VonNeumannAlgebra.mem_commutant_iff.mp (hu n) A hA',
    fun n => VonNeumannAlgebra.mem_commutant_iff.mp (hv n) A hA', rfl⟩

/-- The genuine double multiplier, followed by its bounded Borel
functions and the removal of a distant third window. -/
theorem P_cuts (hf : EvenPair.FixesSeparated M (tangent h p ha) Plane.Profile.standard (P D M)) :
    PlanePair.CommutesSeparated M (tangent h p ha) (P D M) :=
  Anchor.of_graph M _ (P_star D M) fun u v hs =>
    Product.graph M _ (P_star D M) (P_idem D M) (fun _ ht => P_heat D M ht.le)
      hs hf (P_dense D M u v)

theorem spinFlip : IsSpinFlip (D.joint M) (Parity.flip h) := by
  intro w
  rw [D.scalar_original]
  exact Parity.flip_vector h w

theorem even_of_pairs
    (hf : EvenPair.FixesSeparated M (tangent h p ha) Plane.Profile.standard (P D M)) :
    GeneratesEvenSpace (D.joint M) (Parity.flip h) := by
  intro x
  change x ∈ space (D.joint M) stressLabel ↔ _
  refine ⟨Parity.flip_space h D M, fun hx => (projection_iff _ _).mp ?_⟩
  exact PlanePair.fixes_even h M _ (P_vacuum D M) (P_clock D M) (P_cuts D M hf) hx

end StressTensor.IsingIII.Generation
end
