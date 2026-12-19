module

public import StressTensor.IsingIII.Generation.Region
public import StressTensor.IsingIII.DoubleCone.Affine.Wedge

/-! The stress projection has the simultaneous lifting property in the
physical magnetic representation. This step precedes any identification
of its range with the even sector. -/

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
open DoubleCone.Affine (boostRight boostRight_unitary spatial movedWedge movedWedge_unitary)
open QFTInfra.Foundation.Minkowski (IsProperOrthochronous)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Generation
  (GeneratesEvenSpace GeneratesEvenAlgebra wedge)

variable {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)

include hℓ hT

theorem boost_invariant : BoostInvariant D M :=
  boost_of_transfer fun t => ⟨boostRight D M hℓ hT t, boostRight_unitary D M hℓ hT t⟩

theorem P_boost (t : ℝ) (x : GNS.space R) :
    P D M (boostUnitary R 0 t x) = boostUnitary R 0 t (P D M x) := by
  rw [← boostRight_unitary D M hℓ hT]
  exact transfer_projection _ x

theorem P_lorentz (L : Tensor) (hL : IsProperOrthochronous L) (x : GNS.space R) :
    P D M ((Motion.lorentz R hL).U x) = (Motion.lorentz R hL).U (P D M x) := by
  have ht := transfer_projection (movedWedge D M hℓ hT L hL 0) x
  rw [movedWedge_unitary] at ht
  change P D M (GNS.translationUnitary R 0 ((Motion.lorentz R hL).U x)) =
    GNS.translationUnitary R 0 ((Motion.lorentz R hL).U (P D M x)) at ht
  simpa only [GNS.translationUnitary_apply, GNS.translation_zero, one_apply_eq_self] using ht

theorem P_compresses : Wedge.Compresses R (P D M) :=
  compresses (boost_invariant D M hℓ hT) fun e b => ⟨spatial D M hℓ hT e b⟩

theorem P_lifts : Wedge.Lifts R (P D M) :=
  Wedge.lifts h (P_vacuum D M) (P_compresses D M hℓ hT)

/-- The region is an arbitrary proper orthochronous image, including
translations and boosts not stabilizing the standard wedge. -/
theorem generates_wedges (hs : GeneratesEvenSpace (D.joint M) (Parity.flip h))
    (L : Tensor) (hL : IsProperOrthochronous L) (b : Point 2) :
    GeneratesEvenAlgebra (D.joint M) (Parity.flip h) (Edge.localAlg R) (wedge L b) :=
  generates_region (movedWedge D M hℓ hT L hL b) (boost_invariant D M hℓ hT) hs

end StressTensor.IsingIII.Generation
end
