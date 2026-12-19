module

public import StressTensor.IsingIII.WardCharge.Observable.Flow.Vanishing.Magnetic
public import StressTensor.IsingIII.WardCharge.Observable.Density.Main
import StressTensor.IsingIII.WardCharge.Surface.Geometry

/-! A bounded annular representative of the conformal strain has zero
pairing with every integrable interior observation. Approximation takes
place in the original field law, with the representative held fixed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Radial (inside)
open scoped Topology
open UniqueCFT.Coupling (localField localField_le)
open ConformalCharge (Generator strainWindow)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {ℓ : ℝ × ℝ} {T : StressInsertion}

/-- The total conformal charge vanishes even for an arbitrary integrable
observation of the field in the inner ball. -/
theorem interior_zero (h : IsMagneticCFTLimit ν z μ R Δ)
    (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2) (hC : 0 < C) (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    {r : ℝ} {χ : RealTest} (hc : HasCompactSupport ⇑χ)
    (h₁ : ∀ u, radius u ≤ 2 * r → χ u = 1) (g : Generator)
    {Z : TemperedField → ℝ} (hz : Reading.Represents μ T r (strainWindow g χ) Z)
    {F : TemperedField → ℝ} (hF : Measurable[localField (inside (2 * r))] F)
    (hi : Integrable F μ.toMeasure) :
    (∫ φ, Z φ * F φ ∂μ.toMeasure) = 0 := by
  obtain ⟨B, _, hb⟩ := hz.2.1
  have hm : Measurable Z := hz.1.mono (localField_le _) le_rfl
  have hmul {G : TemperedField → ℝ} (hG : Integrable G μ.toMeasure) :
      Integrable (fun φ => Z φ * G φ) μ.toMeasure :=
    hG.bdd_mul hm.aestronglyMeasurable (.of_forall fun φ => hb φ)
  have hopen : IsOpen (inside (2 * r)) :=
    isOpen_lt Surface.radius_continuous continuous_const
  refine local_induction_separated h hopen (fun G => (∫ φ, Z φ * G φ ∂μ.toMeasure) = 0)
    ?_ ?_ ?_ ?_ ?_ F hF hi
  · intro n f hf hu hd
    have he := (hz.2.2 n f hf fun i u h' =>
      Or.inl (show radius u < 2 * r from hu i h').le).2
    exact he.trans (interior_smeared_zero h hℓ hC hT hc h₁ g hf hu hd)
  · simp
  · intro G H _ _ hG hH hg hh
    simp only [Pi.add_apply, mul_add, integral_add (hmul hG) (hmul hH), hg, hh, add_zero]
  · intro c G _ _ hg
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (Z _) c, integral_const_mul, hg, mul_zero]
  · intro G u _ hG _ hu hz' ht
    have ht' := ht.const_mul B
    rw [mul_zero] at ht'
    refine norm_eq_zero.mp (le_antisymm (ge_of_tendsto' ht' fun j => ?_) (norm_nonneg _))
    have hdiff : (∫ φ, Z φ * G φ ∂μ.toMeasure) =
        ∫ φ, Z φ * G φ - Z φ * u j φ ∂μ.toMeasure := by
      rw [integral_sub (hmul hG) (hmul (hu j)), hz' j, sub_zero]
    rw [hdiff, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (((hu j).sub hG).abs.const_mul B) ?_
    refine .of_forall fun φ => ?_
    rw [Real.norm_eq_abs, ← mul_sub, abs_mul, abs_sub_comm (G φ)]
    exact mul_le_mul_of_nonneg_right (hb φ) (abs_nonneg _)

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
