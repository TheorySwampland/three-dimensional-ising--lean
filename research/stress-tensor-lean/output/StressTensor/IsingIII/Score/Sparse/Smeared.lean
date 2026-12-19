module

public import StressTensor.IsingIII.Score.Sparse.Contact
public import StressTensor.IsingIII.Score.Sparse.Union
import StressTensor.IsingIII.Covariance.Sum
import NonzeroQFT.Magnetization

/-! Compact testing of the sparse tensor. Moving the finite sum inside
the integral shows that the random variable itself realizes the specified
smeared mixed limits, with all magnetic contacts included. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization)

variable {ν : CriticalState} {ℓ : ℝ × ℝ} {r : ℝ → ℕ} {W : Weight}
    {z : ℝ → NormalizationFactor} {μ : FieldLaw} {Δ C : ℝ} {T : StressInsertion}

theorem integral_tested (ν : CriticalState) (hW : IsLocalWeight r W)
    (ℓ : ℝ × ℝ) {a : ℝ} (ha : 0 < a) {H : Point 2 → Tensor} (hH : IsTensorTest H)
    {F : SpinConfiguration → ℝ} (hF : Continuous F) :
    (∫ σ, tested ℓ W H a σ * F σ ∂ν.val.toMeasure) =
      ∑' x : Site, ∫ σ, contract (template ℓ W a σ x) (H (latticePoint a x)) *
        F σ ∂ν.val.toMeasure := by
  obtain ⟨s, hs⟩ := Agreement.finite_tensor ha hH
  have h0 (x : Site) (hx : x ∉ s) (σ : SpinConfiguration) :
      contract (template ℓ W a σ x) (H (latticePoint a x)) = 0 := by
    simp [hs x hx, contract]
  have he (σ : SpinConfiguration) :
      tested ℓ W H a σ = ∑ x ∈ s, contract (template ℓ W a σ x) (H (latticePoint a x)) :=
    tsum_eq_sum fun x hx => h0 x hx σ
  rw [tsum_eq_sum (s := s) (fun x hx => by simp only [h0 x hx, zero_mul, integral_zero])]
  simp only [he, Finset.sum_mul]
  apply integral_finsetSum
  intro x _
  simp only [template, contract_smul_left, contract_comm (latticeTensor _ _ _)]
  exact (((hW.continuous a x).mul (continuous_contract ℓ x _)).mul hF).integrable_of_hasCompactSupport
    (.of_compactSpace _)

/-- Exact equality on fine meshes for the actual random variable. -/
theorem Matches.integral_contact (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (z : ℝ → NormalizationFactor) (m : ℕ) (f : Fin m → RealTest) (hf : IsCompactFamily f)
    (H : Point 2 → Tensor) (hH : IsTensorTest H) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ),
      (∫ σ, tested ℓ W H a σ * (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure) =
        smearedMoment ν z ℓ a H f := by
  filter_upwards [h.contact z m f hf H, self_mem_nhdsWithin] with a he ha
  have hc : Continuous (fun σ => ∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_const.mul
      ((continuous_eval_const (f i)).comp (continuous_rawMagnetization ha))
  exact (integral_tested ν hW ℓ ha hH hc).trans he

theorem Matches.centered (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (z : ℝ → NormalizationFactor) {H : Point 2 → Tensor} (hH : IsTensorTest H) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), (∫ σ, tested ℓ W H a σ ∂ν.val.toMeasure) = 0 := by
  have hc : IsCompactFamily (Fin.elim0 : Fin 0 → RealTest) := fun i => Fin.elim0 i
  filter_upwards [h.integral_contact hW z 0 Fin.elim0 hc H hH] with a he
  simpa only [smearedMoment, Fin.prod_univ_zero, mul_one,
    StressTensor.IsingIII.Covariance.integral_contract_zero, tsum_zero] using he

/-- The limiting smeared insertion is unchanged, even at contacts. -/
theorem Matches.tendsto_smeared (h : Matches ν ℓ r W) (hW : IsLocalWeight r W)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (m : ℕ) (f : Fin m → RealTest) (hf : IsCompactFamily f)
    (H : Point 2 → Tensor) (hH : IsTensorTest H) :
    Tendsto (fun a => ∫ σ, tested ℓ W H a σ *
        (∏ i, (z a : ℝ) * rawMagnetization a σ (f i)) ∂ν.val.toMeasure)
      (𝓝[>] (0 : ℝ)) (𝓝 (T.smeared m H f)) :=
  (hT.smearedLimit m f hf H hH).congr'
    ((h.integral_contact hW z m f hf H hH).mono fun _ ha => ha.symm)

end StressTensor.IsingIII.Score.Sparse
end
