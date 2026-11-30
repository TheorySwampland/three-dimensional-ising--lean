module

public import NonzeroQFT.HankelLaplaceUnique
public import NonzeroQFT.SpectralPacketCompactness
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic

/-! Product-moment uniqueness for the joint time and momentum measure. -/

@[expose] public section
noncomputable section
namespace NonzeroQFT

open MeasureTheory Set
open scoped ENNReal InnerProductSpace unitInterval

variable {P : Type*} [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
  [SecondCountableTopology P] [MeasurableSpace P] [BorelSpace P]

/-- A joint finite measure is determined by all monomial moments in the compact
time variable paired with all Fourier characters in the momentum variable. -/
theorem spectralPacketMeasure_eq_of_moments {μ ν : Measure (I × P)}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ (k : ℕ) (y : P),
      (∫ z, (((z.1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((⟪z.2, y⟫_ℝ : ℂ) * Complex.I) ∂μ) =
      (∫ z, (((z.1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((⟪z.2, y⟫_ℝ : ℂ) * Complex.I) ∂ν)) :
    μ = ν := by
  let w (k : ℕ) (z : I × P) := ENNReal.ofReal ((z.1 : ℝ) ^ k)
  have hw (k : ℕ) : Measurable (w k) := by dsimp [w]; fun_prop
  have hwreal (k : ℕ) (z : I × P) : (w k z).toReal = (z.1 : ℝ) ^ k :=
    ENNReal.toReal_ofReal (pow_nonneg z.1.property.1 k)
  have hwlt (k : ℕ) (z : I × P) : w k z < ∞ := ENNReal.ofReal_lt_top
  have hfinite (ρ : Measure (I × P)) [IsFiniteMeasure ρ] (k : ℕ) :
      IsFiniteMeasure (ρ.withDensity (w k)) := by
    apply isFiniteMeasure_withDensity
    apply ne_of_lt
    calc
      (∫⁻ z, w k z ∂ρ) ≤ ∫⁻ _ : I × P, (1 : ℝ≥0∞) ∂ρ := by
        apply lintegral_mono
        intro z
        dsimp only [w]
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (pow_le_one₀ z.1.property.1 z.1.property.2)
      _ < ∞ := by simp
  have hchar (ρ : Measure (I × P)) (k : ℕ) (y : P) :
      charFun ((ρ.withDensity (w k)).map Prod.snd) y =
        ∫ z, (((z.1 : ℝ) ^ k : ℝ) : ℂ) * Complex.exp ((⟪z.2, y⟫_ℝ : ℂ) * Complex.I) ∂ρ := by
    rw [charFun_apply, integral_map measurable_snd.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul (hw k) (ae_of_all _ (hwlt k))]
    simp only [hwreal, Complex.real_smul]
  have hmomentum (k : ℕ) :
      (μ.withDensity (w k)).map Prod.snd = (ν.withDensity (w k)).map Prod.snd := by
    let : IsFiniteMeasure (μ.withDensity (w k)) := hfinite μ k
    let : IsFiniteMeasure (ν.withDensity (w k)) := hfinite ν k
    apply Measure.ext_of_charFun
    funext y
    rw [hchar, hchar, h k y]
  have hrect (A : Set I) (B : Set P) (hA : MeasurableSet A) (hB : MeasurableSet B) :
      μ (A ×ˢ B) = ν (A ×ˢ B) := by
    let R : Set (I × P) := Prod.snd ⁻¹' B
    have hR : MeasurableSet R := measurable_snd hB
    let marginal (ρ : Measure (I × P)) [IsFiniteMeasure ρ] : FiniteMeasure I :=
      ⟨(ρ.restrict R).map Prod.fst, (ρ.restrict R).isFiniteMeasure_map Prod.fst⟩
    have hm (ρ : Measure (I × P)) [IsFiniteMeasure ρ] (k : ℕ) :
        (∫ u : I, (u : ℝ) ^ k ∂((marginal ρ).toMeasure)) =
          ((ρ.withDensity (w k)).map Prod.snd B).toReal := by
      change (∫ u : I, (u : ℝ) ^ k ∂((ρ.restrict R).map Prod.fst)) = _
      rw [integral_map measurable_fst.aemeasurable (by fun_prop),
        Measure.map_apply measurable_snd hB, withDensity_apply _ hR]
      simpa only [hwreal] using
        (integral_toReal (μ := ρ.restrict R) (hw k).aemeasurable (ae_of_all _ (hwlt k)))
    have hmass : marginal μ = marginal ν := by
      apply unitInterval_eq_of_moments
      intro k
      rw [hm, hm, hmomentum]
    have happly (ρ : Measure (I × P)) [IsFiniteMeasure ρ] :
        (marginal ρ).toMeasure A = ρ (A ×ˢ B) := by
      change ((ρ.restrict R).map Prod.fst) A = _
      rw [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA)]
      rfl
    rw [← happly μ, ← happly ν, hmass]
  refine ext_of_generate_finite _ generateFrom_prod.symm isPiSystem_prod ?_ ?_
  · rintro _ ⟨A, hA, B, hB, rfl⟩
    exact hrect A B hA hB
  · simpa only [univ_prod_univ] using hrect univ univ MeasurableSet.univ MeasurableSet.univ

end NonzeroQFT

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory

/-- The mixed power and Fourier transform determines each finite joint packet measure. -/
theorem packetPowerFourier_injective (μ ν : FiniteMeasure PacketPowerMomentum)
    (h : ∀ t, 0 ≤ t → ∀ y, packetPowerFourier μ t y = packetPowerFourier ν t y) : μ = ν := by
  apply FiniteMeasure.toMeasure_injective
  apply NonzeroQFT.spectralPacketMeasure_eq_of_moments
  intro k y
  simpa only [packetPowerFourier, Real.rpow_natCast, mul_comm Complex.I] using
    h (k : ℝ) (Nat.cast_nonneg k) y

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
