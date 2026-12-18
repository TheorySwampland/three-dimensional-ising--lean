module

public import StressTensor.Bump.Uniform.Finite
public import StressTensor.Bump.Uniform.Trace
public import StressTensor.Contact.Test
import StressTensor.Agreement.Expansion
import NonzeroQFT.Magnetization

/-! The actual lattice reading is a finite sample functional on every
compact tensor support. This gives continuity before taking a limit,
with no rate or bound uniform in the mesh as input. -/

@[expose] public section
noncomputable section
namespace StressTensor.Bump.Uniform

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Topology

variable {m : ℕ} {f : Fin m → RealTest} {a : ℝ}
    (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)

theorem magnetic_continuous (ha : 0 < a) (hf : IsCompactFamily f) :
    Continuous (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) := by
  obtain ⟨D, hD⟩ := Agreement.finite_magnetic ha hf
  have he (i : Fin m) (σ : SpinConfiguration) :
      rawMagnetization a σ (f i) = ∑ x ∈ D i, a^3 * spinValue σ x * f i (latticePoint a x) := by
    refine (show rawMagnetization a σ (f i) =
        ∑' x, a^3 * spinValue σ x * f i (latticePoint a x) from
      rawMagnetization_apply_eq_tsum ha σ (f i)).trans ?_
    exact tsum_eq_sum fun x hx => by rw [hD i x hx, mul_zero]
  simp only [he]
  fun_prop

/-- Integrate the actual lattice tensor one component at a time. -/
def latticeWeight (F : SpinConfiguration → ℝ) (x : Site) : Tensor :=
  Matrix.of fun i j => ∫ σ, latticeTensor ℓ σ x i j * F σ ∂ν.val.toMeasure

theorem lattice_contract (F : SpinConfiguration → ℝ) (hF : Continuous F) (x : Site) (A : Tensor) :
    (∫ σ, contract (latticeTensor ℓ σ x) A * F σ ∂ν.val.toMeasure) =
      contract (latticeWeight ν ℓ F x) A := by
  have hi (i j : Fin 3) : Integrable
      (fun σ => latticeTensor ℓ σ x i j * A i j * F σ) ν.val.toMeasure :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (.of_compactSpace _)
  simp only [contract, latticeWeight, Matrix.of_apply, Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_mul_const]
  exact integral_congr_ae (.of_forall fun σ => mul_right_comm _ _ _)

variable {K : Set (Point 2)}

theorem lattice_regular (hK : IsCompact K) (ha : 0 < a) (hf : IsCompactFamily f) :
    let L := fun H => smearedMoment ν z ℓ a H f
    LocalLinear L K ∧ Mollifier.Order L K 0 := by
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  let F := fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)
  refine of_samples (Contact.physicalBox R a) (latticePoint a) (latticeWeight ν ℓ F) ?_
  intro H _ hs
  rw [smearedMoment, tsum_eq_sum (s := Contact.physicalBox R a), sampleSum]
  · exact Finset.sum_congr rfl fun x _ =>
      lattice_contract ν ℓ F (magnetic_continuous z ha hf) x _
  · intro x hx
    have hz : H (latticePoint a x) = 0 := by
      by_contra hn
      exact hx (Contact.mem_physicalBox ha (hR _ (hs (subset_tsupport H hn))))
    simp [hz, contract]

end StressTensor.Bump.Uniform
end
