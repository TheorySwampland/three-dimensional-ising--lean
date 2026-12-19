module

public import StressTensor.IsingIII.Assembly.Background
import StressTensor.IsingIII.OPE.Buffered.Tube.WardCut
import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Glue.Time
import UniqueCFT.Conformal.WardTime

/-! Actual lattice and real-time witnesses with a common continuation.
Equality between continuations is only asserted at distinct points. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open Filter QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (UniformLimit)
open OPE.Buffered.Tube (Block reads_of_continuation sort_time)
open UniqueCFT

/-- For any allowed extra fields, their spectral distribution fixes all
separated readings even when the continued kernels came from different laws. -/
theorem continuation_eq {Λ : Type*} {V : JointDistribution 2 Λ}
    {K L : SeparatedKernel Λ} (hs : JointSpectralSupport V)
    (hK : IsContinuation V K) (hL : IsContinuation V L)
    (n : ℕ) (l : Fin n → Λ) (X : Config 2 n) (hx : Function.Injective X) :
    K n l X = L n l X := by
  obtain ⟨γ, hγ, ht⟩ := UniqueCFT.exists_time_separating_curve X
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hK.analytic n l X hx).continuousAt.tendsto.comp hγ)
    ((hL.analytic n l X hx).continuousAt.tendsto.comp hγ) ?_
  filter_upwards [ht] with t ht'
  obtain ⟨π, hπ⟩ := sort_time (γ t) ht'
  have hi : Function.Injective (γ t) := fun _ _ he => ht' (congrFun he 0)
  let A : Block Λ := ⟨n, l ∘ π, γ t ∘ π⟩
  have he := (reads_of_continuation hs hK A hπ).trans (reads_of_continuation hs hL A hπ).symm
  exact (hK.permutation n l (γ t) hi π).symm.trans (he.trans (hL.permutation n l (γ t) hi π))

#check @magnetic_limit
#check @common_continuation

/-- The original joint distribution and its continuum kernel can both
be chosen before the unique calibration is exhibited. -/
theorem exists_common (ν : CriticalState) :
    ∃ (z : ℝ → NormalizationFactor) (μ : FieldLaw) (R : WightmanFamily 2) (Δ : ℝ)
      (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label)
      (K : SeparatedKernel Label),
      IsMagneticCFTLimit ν z μ R Δ ∧ IsContinuation W K ∧
      ∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ),
        LatticeWitness ν z μ Δ ℓ T C ∧ FieldWitness R Δ T C J W ∧
        UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T := by
  obtain ⟨z, μ, R, Δ, h⟩ := magnetic_limit ν
  obtain ⟨J, W, K, hK, ⟨ℓ, ⟨T, C, hL⟩, hu⟩, hall⟩ := common_continuation h
  refine ⟨z, μ, R, Δ, J, W, K, h, hK, ℓ, ⟨T, C, hL, hall hL⟩, ?_⟩
  rintro r ⟨U, B, hU, _⟩
  exact hu r ⟨U, B, hU⟩

#check @continuation_eq
#print axioms continuation_eq
#check @exists_common
#print axioms exists_common

end StressTensor.IsingIII.Assembly
end
