module

public import StressTensor.Contact.Increment
public import StressTensor.Unit.Covariance
public import StressTensor.Agreement.Sum
import StressTensor.Reflection.Translate

/-! The actual spin reading of a cell after noise integration. Its test
weights are the weights of the lattice moment, with no residual averaging
over the center or extra factor of cell volume. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open Filter MeasureTheory UniqueCFT.Mixing QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open StressTensor.Unit (Cell)
open StressTensor.Agreement

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {a R M : ℝ} {o : Site} {P : Tensor → Cell}

/-- Center and test each of the unnoised cell scores. The magnetic legs
are retained at and beyond the physical radius ρ. -/
def affineCut (ν : CriticalState) (z : ℝ → NormalizationFactor) (P : Tensor → Cell)
    (H : Point 2 → Tensor) (f : Fin m → RealTest) (ρ a : ℝ) : ℝ :=
  ∑' o, ∫ σ, shiftReading o ((P (H (latticePoint a o))).value a⁻¹) σ *
    (∏ i, ∑' y, if ⌈ρ / a⌉₊ ≤ latticeRadius (y - o) then
      ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0) ∂ν.val.toMeasure

theorem value_zero (hp : Cell.Covariant P) (S : ℝ) : (P 0).value S = 0 := by
  simpa only [zero_smul] using hp.smul 0 0 S

theorem affine_sum (ν : CriticalState) (z : ℝ → NormalizationFactor) (hp : Cell.Covariant P)
    (ha : 0 < a) (hw : TestBound H f R M) (ρ : ℝ) :
    affineCut ν z P H f ρ a = ∑ o ∈ physicalBox R a,
      readingCut ν ((P (H (latticePoint a o))).value a⁻¹) (translatedWeight z f a o)
        (outerSize R a) ⌈ρ / a⌉₊ := by
  rw [affineCut,tsum_eq_sum (s := physicalBox R a)]
  · refine Finset.sum_congr rfl fun x hx => ?_
    let w := translatedWeight z f a x
    have hl : SpinLocal (band ⌈ρ/a⌉₊ (outerSize R a))
        (fun σ => ∏ i, leg (w i) ⌈ρ/a⌉₊ (outerSize R a) σ) :=
      local_product fun i _ => leg_local _ _ _
    have he := (((P (H (latticePoint a x))).support a⁻¹).product hl).integral_translate ν x
    rw [readingCut, ← he]
    apply integral_congr_ae
    exact Eventually.of_forall fun σ => by simp only [shiftReading,translated_leg z ha hw hx,w]
  intro x hx
  simp [hw.tensor_off ha x hx,value_zero hp,shiftReading]

theorem template_sum (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f)
    (hw : TestBound H f R M) (ρ : ℝ) :
    (∫ p, cutStep ν z ℓ H f ρ a p) = ∑ o ∈ physicalBox R a,
      readingCut ν (source ℓ (H (latticePoint a o))) (translatedWeight z f a o)
        (outerSize R a) ⌈ρ / a⌉₊ := by
  rw [rawCut_sum ν z ℓ ha hH hf hw]
  exact Finset.sum_congr rfl fun o ho => raw_centered ν z ℓ ha hw ho _

end StressTensor.Contact
end
