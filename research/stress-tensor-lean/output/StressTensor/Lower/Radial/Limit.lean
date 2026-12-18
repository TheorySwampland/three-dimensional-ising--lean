module

public import StressTensor.Lower.Vector
public import StressTensor.Native.Data
import Mathlib.Data.Matrix.Basis
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Translating and integrating a matrix-valued family of local vectors.
The vectors need converge only after projection to a fixed exterior.
The finite polarization expansion avoids an operator-norm assumption. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Radial UniqueCFT.Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {H : Point 2 → Tensor}

def sample (U : Tensor →ₗ[ℝ] Ambient μ) (H : Point 2 → Tensor)
    (G : Ambient μ) (x : Point 2) : ℝ :=
  ⟪shiftLp hμ x (U (H x)),G⟫

private theorem sample_expand (U : Tensor →ₗ[ℝ] Ambient μ) (H : Point 2 → Tensor)
    (G : Ambient μ) (x : Point 2) :
    sample hμ U H G x = ∑ i, ∑ j, H x i j *
      ⟪shiftLp hμ x (U (Matrix.single i j 1)),G⟫ := by
  rw [sample]
  conv => lhs; rw [Matrix.matrix_eq_sum_single (H x)]
  simp only [map_sum,sum_inner]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have he : Matrix.single i j (H x i j) = H x i j • (Matrix.single i j 1 : Tensor) := by
    rw [Matrix.smul_single,smul_eq_mul,mul_one]
  rw [he,map_smul,map_smul,real_inner_smul_left]

private theorem compact_entry (hH : IsTensorTest H) (i j : Fin 3) :
    HasCompactSupport (fun x => H x i j) :=
  hH.1.comp_left (g := fun A : Tensor => A i j) rfl

private theorem integrable_entry (hH : IsTensorTest H) (i j : Fin 3) (u G : Ambient μ) :
    Integrable (fun x => H x i j * ⟪shiftLp hμ x u,G⟫) volume :=
  ((hH.2.2 i j).continuous.mul ((shiftLp_continuous hμ u).inner
    (show Continuous (fun _ : Point 2 => G) from continuous_const))).integrable_of_hasCompactSupport
      ((compact_entry hH i j).mul_right)

private theorem integral_sample (U : Tensor →ₗ[ℝ] Ambient μ) (hH : IsTensorTest H)
    (G : Ambient μ) :
    (∫ x, sample hμ U H G x) =
       ∑ i, ∑ j, ∫ x, H x i j * ⟪shiftLp hμ x (U (Matrix.single i j 1)),G⟫ := by
  simp_rw [sample_expand]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => integral_finsetSum _ (fun j _ => ?_)
    exact integrable_entry hμ hH i j _ G
  exact fun i _ => integrable_finsetSum _ (fun j _ => integrable_entry hμ hH i j _ G)

private theorem limit_entry {u : ℝ → Ambient μ} {v : Ambient μ}
    (ht : Tendsto u (𝓝[>] 0) (𝓝 v)) (hH : IsTensorTest H) (i j : Fin 3) (G : Ambient μ) :
    Tendsto (fun r => ∫ x, H x i j * ⟪shiftLp hμ x (u r),G⟫) (𝓝[>] 0)
      (𝓝 (∫ x, H x i j * ⟪shiftLp hμ x v,G⟫)) := by
  have hi := (hH.2.2 i j).continuous.integrable_of_hasCompactSupport
    (μ := volume) (compact_entry hH i j)
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => ‖H x i j‖ * ((‖v‖ + 1) * ‖G‖))
    (Eventually.of_forall fun r => (integrable_entry hμ hH i j (u r) G).aestronglyMeasurable)
    ?_ (hi.norm.mul_const _) ?_
  · filter_upwards [ht.norm.eventually_le_const (lt_add_one _)] with r hr
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans ?_) (norm_nonneg _)
    rw [LinearIsometry.norm_map]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  exact Eventually.of_forall fun x =>
    ((((shiftLp hμ x).continuous.tendsto _).comp ht).inner
      (𝕜 := ℝ) (tendsto_const_nhds (x := G))).const_mul _

theorem integral_limit {U : ℝ → Tensor →ₗ[ℝ] Ambient μ} {V : Tensor →ₗ[ℝ] Ambient μ}
    (ht : ∀ A, Tendsto (fun r => U r A) (𝓝[>] 0) (𝓝 (V A)))
    (hH : IsTensorTest H) (G : Ambient μ) :
    Tendsto (fun r => ∫ x, sample hμ (U r) H G x) (𝓝[>] 0) (𝓝 (∫ x, sample hμ V H G x)) := by
  simp_rw [fun W => integral_sample hμ W hH G]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    limit_entry hμ (ht _) hH i j G

end StressTensor.Lower.Radial
end
