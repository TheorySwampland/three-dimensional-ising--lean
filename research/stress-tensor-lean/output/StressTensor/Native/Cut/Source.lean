module

public import StressTensor.Affine.Comparison
public import StressTensor.Native.Fourier.Source

/-! An explicit L² source for the finite affine experiment. Each summand
is the translated cropped score in detector units. The source is linear
in the unrestricted tensor before any weak limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Cut

open Filter QFTInfra.Foundation UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open MeasureTheory StressTensor.Affine
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {Δ : ℝ} {ρ : RealTest} {R M : ℝ} {s : ℕ} {A : Tensor}

def term (ν : CriticalState) (s : ℕ) (M : ℝ) (i : Site) : Tensor →ₗ[ℝ] Mirror.Ambient ν where
  toFun A := Mirror.reading ν ((fixed_local ν s M A).shift i)
  map_add' A B := by
    apply Lp.ext
    filter_upwards [Mirror.reading_ae ν ((fixed_local ν s M (A+B)).shift i),
      Lp.coeFn_add (Mirror.reading ν ((fixed_local ν s M A).shift i))
        (Mirror.reading ν ((fixed_local ν s M B).shift i)),
      Mirror.reading_ae ν ((fixed_local ν s M A).shift i),
      Mirror.reading_ae ν ((fixed_local ν s M B).shift i)] with σ h1 h2 h3 h4
    rw [h1,h2,Pi.add_apply,h3,h4,fixed_add]
    rfl
  map_smul' c A := by
    apply Lp.ext
    filter_upwards [Mirror.reading_ae ν ((fixed_local ν s M (c • A)).shift i),
      Lp.coeFn_smul c (Mirror.reading ν ((fixed_local ν s M A).shift i)),
      Mirror.reading_ae ν ((fixed_local ν s M A).shift i)] with σ h1 h2 h3
    rw [RingHom.id_apply,h1,h2,Pi.smul_apply,h3,fixed_smul]
    rfl

theorem term_ae (ν : CriticalState) (s : ℕ) (M : ℝ) (i : Site) (A : Tensor) :
    term ν s M i A =ᵐ[ν.val.toMeasure] fun σ => (s:ℝ)^(-3:ℝ) * cropped ν s M A i σ := by
  unfold cropped
  rw [← increment_shift]
  exact Mirror.reading_ae ν ((fixed_local ν s M A).shift i)

def source (ν : CriticalState) (ρ : RealTest) (R : ℝ) (s : ℕ) (M : ℝ) :
    Tensor →ₗ[ℝ] Mirror.Ambient ν :=
  ∑ i ∈ innerBox R, ρ (latticePoint R⁻¹ i) • term ν s M i

theorem source_apply (ν : CriticalState) (ρ : RealTest) (R : ℝ) (s : ℕ) (M : ℝ) (A : Tensor) :
    source ν ρ R s M A = ∑ i ∈ innerBox R, ρ (latticePoint R⁻¹ i) • term ν s M i A := by
  simp only [source, LinearMap.sum_apply, LinearMap.smul_apply]

def raw (ν : CriticalState) (ρ : RealTest) (R : ℝ) (s : ℕ) (M : ℝ) (A : Tensor)
    (σ : SpinConfiguration) : ℝ :=
  ∑ i ∈ innerBox R, ρ (latticePoint R⁻¹ i) * ((s:ℝ)^(-3:ℝ) * cropped ν s M A i σ)

theorem source_ae (ν : CriticalState) (ρ : RealTest) (R : ℝ) (s : ℕ) (M : ℝ) (A : Tensor) :
    source ν ρ R s M A =ᵐ[ν.val.toMeasure] raw ν ρ R s M A := by
  rw [source_apply]
  have he (i : Site) : (ρ (latticePoint R⁻¹ i) • term ν s M i A) =ᵐ[ν.val.toMeasure]
      fun σ => ρ (latticePoint R⁻¹ i) * ((s:ℝ)^(-3:ℝ) * cropped ν s M A i σ) := by
    filter_upwards [Lp.coeFn_smul (ρ (latticePoint R⁻¹ i)) (term ν s M i A),
      term_ae ν s M i A] with σ h1 h2
    rw [h1,Pi.smul_apply,h2,smul_eq_mul]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr he] with σ h
  exact Finset.sum_congr rfl fun i _ => h i

theorem raw_local (hR : 0 < R) (hM : 0 ≤ M) (hm : (s:ℝ)*M ≤ R/16) :
    SpinLocal (outerBox R) (raw ν ρ R s M A) := by
  intro σ τ h
  apply Finset.sum_congr rfl
  intro i hi
  rw [cropped_local hR hM hm hi σ τ h]

theorem source_pair {G : SpinConfiguration → ℝ} (hG : MemLp G 2 ν.val.toMeasure) :
    (∫ σ, source ν ρ R s M A σ * G σ ∂ν.val.toMeasure) = cut ν ρ A G R s M := by
  have ht : (∫ σ, source ν ρ R s M A σ * G σ ∂ν.val.toMeasure) =
      ⟪source ν ρ R s M A,hG.toLp G⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hG.coeFn_toLp] with σ h
    rw [Real.inner_apply,h]
  rw [ht,source_apply,sum_inner,cut,Affine.probe,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left, L2.inner_def, mul_left_comm ((s:ℝ)^(-3:ℝ))]
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hG.coeFn_toLp,term_ae ν s M i A] with σ hg he
  rw [Real.inner_apply,hg,he,mul_assoc]

end StressTensor.Native.Cut
end
