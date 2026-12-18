module

public import StressTensor.Contact.Test
public import StressTensor.Agreement.CutExpansion
public import StressTensor.Agreement.Removal
public import NonzeroQFT.AtlasUpperCubeGeometry

/-! Express exterior deletion as an exact integer-radius cutoff. This
keeps the discrete cubic symmetries, including at the innermost shell. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Contact (TestBound physicalBox)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Topology

variable {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}
    {a R M : ℝ}

/-- The ordinary integral at one stress site, with every magnetic label
outside its cube of lattice radius n. Equality is retained in the mask. -/
def rawCut (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (H : Point 2 → Tensor) (f : Fin m → RealTest) (a : ℝ) (o : Site) (n : ℕ) : ℝ :=
  ∫ σ, contract (latticeTensor ℓ σ o) (H (latticePoint a o)) *
    (∏ i, ∑' y, if n ≤ latticeRadius (y - o) then
      ((z a : ℝ) * a^3 * f i (latticePoint a y)) * spinValue σ y else 0) ∂ν.val.toMeasure

/-- A signed estimate for one dyadic increment at a single site. Both
constants can depend on the order, the windows and their common bound. -/
def DyadicBound (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) : Prop :=
  ∀ (m : ℕ) (f : Fin m → RealTest), IsCompactFamily f →
    ∀ H : Point 2 → Tensor, IsTensorTest H → ∀ R M : ℝ, TestBound H f R M →
      ∃ C η : ℝ, 0 < C ∧ 0 < η ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
        ∀ o ∈ physicalBox R a, ∀ t : ℕ, 0 < t → a * t ≤ 1 →
          |rawCut ν z ℓ H f a o (t / 2) - rawCut ν z ℓ H f a o t| ≤
            C * a^3 * (a * t)^η

theorem rawCut_sum (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f) (hw : TestBound H f R M)
    (ρ : ℝ) :
    (∫ p, cutStep ν z ℓ H f ρ a p) =
      ∑ o ∈ physicalBox R a, rawCut ν z ℓ H f a o ⌈ρ / a⌉₊ := by
  have he (y o : Site) :
      ρ ≤ ‖latticePoint a y - latticePoint a o‖ ↔ ⌈ρ / a⌉₊ ≤ latticeRadius (y - o) := by
    rw [← dist_eq_norm, UniqueCFT.Observation.site_distance ha, Nat.ceil_le, div_le_iff₀' ha]
  rw [integral_cutStep ν z ℓ ha hH hf ρ, tsum_eq_sum (s := physicalBox R a)]
  · simp only [rawCut, he]
  intro o ho
  simp [hw.tensor_off ha o ho, contract]

theorem rawCut_zero_sum (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (ha : 0 < a) (hH : IsTensorTest H) (hf : IsCompactFamily f) (hw : TestBound H f R M) :
    smearedMoment ν z ℓ a H f = ∑ o ∈ physicalBox R a, rawCut ν z ℓ H f a o 0 := by
  have he : cut (m := m) 0 a = Set.univ :=
    Set.eq_univ_of_forall fun _ _ => norm_nonneg _
  simpa only [cutStep, he, Set.indicator_univ, (integral_step ν z ℓ ha hH hf).2,
    zero_div, Nat.ceil_zero] using rawCut_sum ν z ℓ ha hH hf hw 0

end StressTensor.Agreement
end
