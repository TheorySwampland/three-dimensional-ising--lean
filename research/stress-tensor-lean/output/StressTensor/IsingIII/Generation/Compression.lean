module

public import StressTensor.IsingIII.Generation.Transfer
public import StressTensor.IsingIII.Generation.Wedge.Main
public import StressTensor.IsingIII.Generation.Lift.Main
public import StressTensor.IsingIII.QuarterTurn.Wedge
public import StressTensor.IsingIII.DoubleCone.Affiliation
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! A right-wedge calculation gives compression in every common chart.
The stress algebra need not have a cyclic vacuum on the full magnetic
space. Its vacuum orbit determines the one global sector projection. -/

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
open DoubleCone (Transfer wedge)
open UniqueCFT.Geometry.Wedge (conjugate conjugate_mul conjugate_inv conjugate_commutant)
open UniqueCFT.Modular (standard cyclic_conjugate unitary unitary_covariant)
open UniqueCFT.Modular.Bisognano (right wedge_boost)
open UniqueCFT.Modular.Inclusion (StandardAt)

variable {O : Set (Point 2)} (T : Transfer D M wedge O)

theorem right_algebra (R : WightmanFamily 2) : Edge.localAlg R wedge = right R := by
  have he : wedge = Diamond.nullFrame ⁻¹' Geometry.Wedge.region 0 :=
    Set.ext fun _ => UniqueCFT.Modular.Bisognano.wedge_mem.symm
  rw [he]
  rfl

theorem right_net_le (D : Source h p ha) (M : Unit.Model μ R p) :
    net D M wedge ≤ right R := by
  have he := net_le D M 1 0
  rwa [DoubleCone.right_region, right_algebra] at he

include T in
theorem transfer_standard : StandardAt (Edge.localAlg R O) (GNS.vacuum R) := by
  have hs := QuarterTurn.standard_right h
  have hm : conjugate T.U (right R) = Edge.localAlg R O := by
    rw [← right_algebra, T.algebra]
  exact ⟨cyclic_conjugate hs.1 T.vacuum hm,
    cyclic_conjugate hs.2 T.vacuum (by rw [← hm, conjugate_commutant])⟩

include T in
theorem transfer_le : net D M O ≤ Edge.localAlg R O := by
  rw [← T.algebra, ← transfer_net T, right_algebra]
  exact Geometry.Wedge.conjugate_mono _ (right_net_le D M)

/-- Invariance of the stress algebra under the actual right-wedge boosts. -/
def BoostInvariant (D : Source h p ha) (M : Unit.Model μ R p) : Prop :=
  ∀ t : ℝ, conjugate (boostUnitary R 0 t) (net D M wedge) ≤ net D M wedge

theorem boost_of_transfer
    (hb : ∀ t : ℝ, ∃ B : Transfer D M wedge wedge, B.U = boostUnitary R 0 t) :
    BoostInvariant D M := by
  intro t
  obtain ⟨B,hB⟩ := hb t
  rw [← hB, transfer_net B]

include T in
theorem transfer_invariant (hb : BoostInvariant D M)
    (hs : StandardAt (Edge.localAlg R O) (GNS.vacuum R)) (t : ℝ) :
    conjugate (unitary (standard hs.1 hs.2) t) (net D M O) ≤ net D M O := by
  have hr := QuarterTurn.standard_right h
  have hm : conjugate T.U (right R) = Edge.localAlg R O := by
    rw [← right_algebra, T.algebra]
  have ht : unitary (standard hr.1 hr.2) t = boostUnitary R 0 t :=
    wedge_boost (Wick.actualPair h.2.1.reconstruction) (Unit.wedge_duality h).symm.le t
  rw [unitary_covariant hr.1 hr.2 hm T.vacuum hs.1 hs.2, ht,
    conjugate_mul, conjugate_mul, ← transfer_net T, conjugate_inv]
  exact Geometry.Wedge.conjugate_mono _ (hb t)

include T in
/-- Every bounded magnetic operator has one bounded stress representative
on the projected sector, with no loss of norm. -/
theorem compress (hb : BoostInvariant D M) (A : GNS.space R →L[ℂ] GNS.space R)
    (hA : A ∈ Edge.localAlg R O) :
    ∃ B ∈ net D M O, ‖B‖ ≤ ‖A‖ ∧ B * P D M = P D M * B ∧
      ∀ x, B (P D M x) = P D M (A (P D M x)) := by
  have hs := transfer_standard T
  exact Lift.compression_of_invariant hs.1 hs.2 (transfer_le T)
    (transfer_invariant T hb hs) (P_orbit D M T.openTarget T.target) A hA

theorem compresses (hb : BoostInvariant D M)
    (hm : ∀ e b, Nonempty (Transfer D M wedge (Schur.region e b))) :
    Wedge.Compresses R (P D M) := by
  intro e b A hA
  obtain ⟨V⟩ := hm e b
  obtain ⟨B,hB,hc⟩ := compress V hb A hA
  exact ⟨B, transfer_le V hB, hc⟩

theorem lifts (hb : BoostInvariant D M)
    (hm : ∀ e b, Nonempty (Transfer D M wedge (Schur.region e b))) :
    Wedge.Lifts R (P D M) :=
  Wedge.lifts h (P_vacuum D M) (compresses hb hm)

end StressTensor.IsingIII.Generation
end
