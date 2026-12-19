module

public import StressTensor.IsingIII.Assembly.Separated

/-! One Euclidean continuation for the original fields and all positive
lattice realizations of the chosen magnetic limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Assembly

open QFTInfra.Foundation
open QFTInfra.WightmanAxiom (JointField JointDistribution WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
  (Label stressLabel IsContinuation SeparatedKernel orderedLabels wickFactor)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct
  (UniformLimit)
open UniqueCFT

/-- All separated components, in the real-time basis, with each time
index converted by the prescribed Wick factor. -/
def ReadsLattice (K : SeparatedKernel Label) (T : StressInsertion) : Prop :=
  ∀ {k m n : ℕ} (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)
    (x : Config 2 k) (y : Config 2 m), IsSeparated x y →
    K n (orderedLabels i j e) (fun u => Sum.elim x y (e u)) =
      (∏ v, wickFactor (i v) (j v)) *
      (T.kernel k m x y (fun v => Matrix.single (i v) (j v) 1) : ℂ)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ}

#check @lattice
#check @common_fields
#check @separated_reading

/-- The limit has a positive lattice realization. The field, distribution
and continuation are fixed independently of the choice of that realization. -/
theorem common_continuation (h : IsMagneticCFTLimit ν z μ R Δ) :
    ∃ (J : JointField 2 (GNS.space R) Label) (W : JointDistribution 2 Label)
      (K : SeparatedKernel Label), IsContinuation W K ∧
      (∃! ℓ : ℝ × ℝ, ∃ (T : StressInsertion) (C : ℝ), LatticeWitness ν z μ Δ ℓ T C) ∧
      ∀ {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ}, LatticeWitness ν z μ Δ ℓ T C →
        FieldWitness R Δ T C J W ∧ UniformLimit Δ C K none stressLabel ∧ ReadsLattice K T := by
  obtain ⟨J, W, hf⟩ := common_fields h
  have exist := lattice h
  obtain ⟨ℓ, T, C, hL⟩ := exist.exists
  have hF := hf hL.units hL.stress
  obtain ⟨K, hK, _⟩ := hF.ope Label J none stressLabel W hF.original
  refine ⟨J, W, K, hK, exist, ?_⟩
  intro r U B hU
  have hu := hf hU.units hU.stress
  exact ⟨hu, hu.uniform hu.original hK, fun i j e x y hs => separated_reading hU hu hK i j e x y hs⟩

#check @common_continuation
#print axioms common_continuation

end StressTensor.IsingIII.Assembly
end
