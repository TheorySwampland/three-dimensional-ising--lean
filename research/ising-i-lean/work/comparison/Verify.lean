import IsingI.Comparison
import IsingI.Ordinary.Monotone
import IsingI.WireBound.Monotone
import IsingI.Barrier.GKS
import IsingI.Compose
import IsingI.LawUnique

open Filter IsingI QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

example (ν : CriticalState) (p : NormalizationTest) {a : ℕ → ℝ} (ha : IsVanishingMesh a) :
    ∃ (N : ℕ → ℕ) (δ C : ℝ), (∀ j, 0 < N j) ∧ 0 < δ ∧ δ ≤ 1 ∧ 0 < C ∧
      ∀ᶠ j in atTop, δ ≤ a j * (N j : ℝ) ∧ 0 < normalization ν p (a j) ∧
        (normalization ν p (a j))⁻¹ * (a j)^3 ≤
          C * ((normalization ν selectionTest (N j : ℝ)⁻¹)⁻¹ * ((N j : ℝ)⁻¹)^3) :=
  exists_mesh_comparison ν p ha

#print axioms IsingI.exists_mesh_comparison
#print axioms IsingI.tendsto_comp_field
#print axioms IsingI.law_limit_unique
#print axioms IsingI.Barrier.P_mono_coupling
#print axioms IsingI.Barrier.P_add_le
#print axioms IsingI.Barrier.mean_mono_coupling
#print axioms IsingI.Barrier.mean_le_of_embedding
#print axioms IsingI.Barrier.correlation_nonneg
#print axioms IsingI.Barrier.correlation_mono_coupling
#print axioms IsingI.Barrier.correlation_le_of_embedding
#print axioms IsingI.BoxHit.ordinaryMean_le
#print axioms IsingI.WireBound.mag_mono
#print axioms IsingI.WireBound.wire_mono
