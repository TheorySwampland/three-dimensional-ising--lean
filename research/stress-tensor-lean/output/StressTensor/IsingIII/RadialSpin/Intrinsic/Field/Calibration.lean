module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Field.Detection
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Detection.Reference
import StressTensor.IsingIII.RealTime.Candidate.Observation

/-! A single coefficient fixes the corrected radial tensor, the physical
point readings in every magnetic normalization, and the exterior kernel
for every positive stress realization. -/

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

open scoped InnerProductSpace

/-- The coefficient is chosen before varying the auxiliary probe or
mesh and before choosing a positive calibration of the separated kernel.
The radial pairing holds at arbitrary distinct exterior points. -/
theorem RadialLimit.calibrated (D : RealTime.Source h p ha)
    (hY : IsTensorField Y σ S Δ V) (hm : ∀ v, Y.scalarVector σ v = GNS.vector R v)
    {s : FieldIdentity.Candidate Y S} {O : Set (Point 2)}
    {u : Fin 3 → Fin 3 → Sphere (Probe.law η p)} (hu : RadialLimit h p ha s O u) :
    ∃! c : ℂ,
      (∀ i j, correct u i j = c • embed (D.W (Matrix.single i j 1))) ∧
      (∀ {p' : NormalizationTest} {a' : ℕ → ℝ} {ha' : IsVanishingMesh a'},
        ∀ (D' : RealTime.Source h p' ha') (M' : RealTime.Unit.Model η R p'),
          FieldIdentity.Detects h s.points (RealTime.bT D' M') c) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, (0 < ℓ.1 ∧ 0 < ℓ.2) →
        IsStressEnergyTensor ν z η Δ ℓ T C →
        ∀ {n : ℕ} {Z : Config 2 n}, Function.Injective Z → (∀ k, 1 < radius (Z k)) →
        ∀ i j, ⟪embed (exterior h p ha Z), correct u i j⟫_ℂ =
          c * (T.kernel 1 n ![0] Z ![Matrix.single i j 1] : ℂ) := by
  obtain ⟨c, hc, he⟩ := hu.proportional h p ha (RealTime.Candidate.candidate_law h hY hm s) D
  have hd := (detects_iff_radial h p ha D (RealTime.Unit.model h p) (hu.reads h p ha) c).mpr hc
  refine ⟨c, ⟨hc, ?_, ?_⟩, fun d h' => he d h'.1⟩
  · intro p' a' ha' D' M'
    rw [← stress_points_eq D (RealTime.Unit.model h p) D' M']
    exact hd
  intro ℓ T C hℓ hT n Z hi ho
  exact complex_exterior h p ha D.tensor D.coherent (D.represents hℓ hT) hc hi ho

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
