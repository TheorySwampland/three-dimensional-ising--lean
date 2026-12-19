module

public import StressTensor.IsingIII.FieldIdentity.Main
public import StressTensor.IsingIII.FieldIdentity.Containment.Move
public import StressTensor.IsingIII.FieldIdentity.Symmetry

/-! # The local tensor comparison on the original magnetic representation -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport IsAffiliated)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RealTime
open StressTensor.IsingIII.RealTime.Oscillation (complexify)
open scoped SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
    {Λ : Type*} {J : JointField 2 (GNS.space R) Λ} {S : JointField.TensorLabel 2 Λ}

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (RealAffiliatedOn LocallyRealAffiliated IsTensorField UniqueLocalTensor doubleCone)
open QFTInfra.Foundation.Minkowski

/-- Monotonicity uses the reverse inclusion of commutants. -/
theorem affiliated_mono {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A : E →ₗ.[ℂ] E} {M N : VonNeumannAlgebra E}
    (ha : IsAffiliated A M) (hm : M ≤ N) : IsAffiliated A N := by
  refine ⟨ha.1, fun B hb => ha.2 B ?_⟩
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun C hc =>
    VonNeumannAlgebra.mem_commutant_iff.mp hb C (hm hc)

/-- A real window supported in a wedge is already supported in one
of the double cones used by the local tensor hypothesis. -/
theorem wedge_of_local (hl : LocallyRealAffiliated J S (Edge.localAlg R))
    (e : Circle) (b : Point 2) (i j : Fin 3) :
    RealAffiliatedOn J (S i j) (Schur.region e b) (Edge.localAlg R (Schur.region e b)) := by
  intro f hf hs
  obtain ⟨x,y,ht,hu,hv⟩ := interval_in_wedge hf.isCompact hs
  exact affiliated_mono (hl x y ht i j f hf hu) (Edge.localAlg_mono R hv)

variable {V : JointDistribution 2 Λ} {σ : Λ}

/-- Only the physical hypotheses of the comparison problem enter here.
No spectral restriction on the action of a tensor on excited states is used. -/
theorem candidate_of_local (hY : IsTensorField J σ S Δ V)
    (hm : ∀ v, J.scalarVector σ v = GNS.vector R v)
    (hl : LocallyRealAffiliated J S (Edge.localAlg R)) : Candidate J S where
  regular := hY.regular
  spectral := ⟨V,hY.represents,hY.spectral⟩
  vacuum := hm []
  magnetic := magnetic_of_original σ (fun v _ => hm v)
  self := hY.tensor
  translates := fun a => (fixed_translations hm hY.translation a).2.2
  wedge := wedge_of_local hl

theorem uniqueLocalTensor (D : Source h p ha) (M : RealTime.Unit.Model μ R p)
    (hd : ∀ (Λ : Type) (Y : JointField 2 (GNS.space R) Λ) (σ : Λ)
      (S : JointField.TensorLabel 2 Λ) (V : JointDistribution 2 Λ), IsTensorField Y σ S Δ V →
      (∀ v, Y.scalarVector σ v = GNS.vector R v) → LocallyRealAffiliated Y S (Edge.localAlg R) →
      ∀ s : Candidate Y S, ∃! c, Detects h s.points (bT D M) c) :
    UniqueLocalTensor (D.joint M) (Edge.localAlg R) Δ := by
  intro L Y l A W hY he hl
  have hm (v : List RealTest) : Y.scalarVector l v = GNS.vector R v :=
    (he v).trans (D.joint_original M v)
  have s := candidate_of_local hY hm hl
  exact s.unique_closure D M (hd L Y l A W hY hm hl s)

end StressTensor.IsingIII.FieldIdentity
