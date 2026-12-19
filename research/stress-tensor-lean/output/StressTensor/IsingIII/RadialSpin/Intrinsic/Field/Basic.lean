module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Dilation.Main
public import StressTensor.IsingIII.DoubleCone.Region.Domain
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.Definition.Field
import StressTensor.IsingIII.StarCore.Interval.Basic
import UniqueCFT.Conformal.Diamond.FutureRegion

/-! Read the unit physical diamond and the actual dilation action
directly from the shared field axioms and scalar-word equality. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open QFTInfra.Foundation UniqueCFT
open QFTInfra.WightmanAxiom (WightmanFamily JointField)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open UniqueCFT.GNS.Spectrum
open QFTInfra.WightmanAxiom (JointDistribution)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (IsTensorField LocallyRealAffiliated RealAffiliatedOn doubleCone)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z η R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
variable {Λ : Type*} {Y : JointField 2 (GNS.space R) Λ} {σ : Λ}
    {S : JointField.TensorLabel 2 Λ} {V : JointDistribution 2 Λ}

theorem unit_doubleCone : doubleCone (-Diamond.time) Diamond.time = DoubleCone.cone :=
  StarCore.Interval.standard

theorem affiliated_unit (hl : LocallyRealAffiliated Y S (Edge.localAlg R)) :
    ∀ i j, RealAffiliatedOn Y (S i j) DoubleCone.cone (Edge.localAlg R DoubleCone.cone) := by
  have ht : Diamond.time - -Diamond.time ∈ Minkowski.openFutureCone 2 := by
    rw [sub_neg_eq_add, ← two_smul ℝ]
    exact Diamond.Future.future_time zero_lt_two
  rw [← unit_doubleCone]
  exact hl _ _ ht

theorem field_dilations (h : IsMagneticCFTLimit ν z η R Δ)
    (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v) :
    ∀ i j, ∀ r : ℝ, 0 < r →
      Y.Scales (Diamond.dilationUnitary h.2.1.reconstruction h.2.2.1.1 r) r 3 (S i j) :=
  scales_actual h (σ := σ) hm hY.dilation

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
