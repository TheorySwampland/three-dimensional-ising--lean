module

public import StressTensor.IsingIII.WardCharge.Observable.Pair.Main
import Mathlib.Probability.IdentDistrib
import Mathlib.Tactic.Linarith

/-! Local preservation of the magnetic law suffices to preserve the first
moment of each interior observation. The pairing bound then holds uniformly
throughout the time interval, with no global measurability of the flow. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Flow

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r δ : ℝ}
    {F G Z : TemperedField → ℝ}

/-- A single constant controls the pairing for all allowed times. -/
theorem exists_flow_pair_bound (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r)
    (P : ℝ → TemperedField → TemperedField)
    (hp : ∀ t, |t| < δ → Measurable[localField (inside (2*r)), localField (inside r)] (P t))
    (hm : ∀ t, |t| < δ → ∀ E : Set TemperedField, MeasurableSet[localField (inside r)] E →
      μ.toMeasure (P t ⁻¹' E) = μ.toMeasure E) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ F G : TemperedField → ℝ,
      Measurable[localField (inside r)] F → Measurable[localField (outside (4*r))] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure →
      ∀ t : ℝ, |t| < δ →
      Integrable (fun φ => F (P t φ) * G φ) μ.toMeasure ∧
      (∫ φ, |F (P t φ) * G φ| ∂μ.toMeasure) ≤
        D * (∫ φ, |F φ| ∂μ.toMeasure) * (∫ φ, |G φ| ∂μ.toMeasure) := by
  obtain ⟨D, hD, hb⟩ := exists_pair_bound h (show 2 * r < 4 * r by linarith only [hr])
  refine ⟨D, hD, ?_⟩
  intro F G hF hG hf hg t ht
  have hcomp := hF.comp (hp t ht)
  have ha := hF.mono (localField_le _) le_rfl
  have hc := hcomp.mono (localField_le _) le_rfl
  have he : ProbabilityTheory.IdentDistrib F (F ∘ P t) μ.toMeasure μ.toMeasure := by
    refine ⟨ha.aemeasurable, hc.aemeasurable, ?_⟩
    ext E hE
    rw [Measure.map_apply ha hE, Measure.map_apply hc hE]
    exact (hm t ht _ (hF hE)).symm
  have heq : (∫ φ, |F φ| ∂μ.toMeasure) = ∫ φ, |F (P t φ)| ∂μ.toMeasure := by
    simpa only [Function.comp_apply, Real.norm_eq_abs] using he.norm.integral_eq
  rw [heq]
  exact hb _ G hcomp hG (he.integrable_snd hf) hg

end StressTensor.IsingIII.WardCharge.Observable.Flow
end
