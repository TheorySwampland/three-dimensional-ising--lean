module

public import StressTensor.IsingIII.WardCharge.Observable.Pair.Main
public import UniqueCFT.Field.Coupling.Shift
import StressTensor.Ward.Dilation
import UniqueCFT.Conformal.Radial.Ball
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-! The translated inner observation still lies inside a fixed ball.
Stationarity preserves its first moment, so the same product bound
controls every shift in the entire permitted range. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Coupling (localField localField_le shift)
open UniqueCFT.Radial (inside outside)
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ r : ℝ} {U : Set (Point 2)}
    {F G Z : TemperedField → ℝ} {x : Point 2}

theorem shifted_local (hF : Measurable[localField (inside r)] F) (hx : radius x < r / 2) :
    Measurable[localField (inside (2*r))] (fun φ => F (shift x φ)) := by
  have hsub : (fun u => u + x) '' inside r ⊆ inside (2*r) := by
    rintro _ ⟨u, hu, rfl⟩
    change radius u < r at hu
    exact (UniqueCFT.Radial.radius_add u x).trans_lt
      (by linarith only [hu, hx, show 0 ≤ radius u from Real.sqrt_nonneg _])
  exact (hF.comp (UniqueCFT.Coupling.measurable_shift_local x _)).mono
    (UniqueCFT.Coupling.localField_mono hsub) le_rfl

theorem shifted_first_moment (h : IsMagneticCFTLimit ν z μ R Δ)
    (hF : Integrable F μ.toMeasure) (x : Point 2) :
    Integrable (fun φ => F (shift x φ)) μ.toMeasure ∧
    (∫ φ, |F (shift x φ)| ∂μ.toMeasure) = ∫ φ, |F φ| ∂μ.toMeasure := by
  have hmp := Ward.shift_preserving h.1.1 h.2.1.nonzero x
  refine ⟨(hmp.integrable_comp hF.aestronglyMeasurable).mpr hF, ?_⟩
  have he := integral_map hmp.measurable.aemeasurable
    (f := fun φ => |F φ|) (by rw [hmp.map_eq]; exact hF.abs.aestronglyMeasurable)
  rw [hmp.map_eq] at he
  exact he.symm

/-- A bound on the full translated interval, with both observations and
the translation vector chosen after the constant. -/
theorem exists_shifted_pair_bound (h : IsMagneticCFTLimit ν z μ R Δ) (hr : 0 < r) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ F G : TemperedField → ℝ,
      Measurable[localField (inside r)] F → Measurable[localField (outside (4*r))] G →
      Integrable F μ.toMeasure → Integrable G μ.toMeasure →
      ∀ x : Point 2, radius x < r / 2 →
      Integrable (fun φ => F (shift x φ) * G φ) μ.toMeasure ∧
      (∫ φ, |F (shift x φ) * G φ| ∂μ.toMeasure) ≤
        D * (∫ φ, |F φ| ∂μ.toMeasure) * (∫ φ, |G φ| ∂μ.toMeasure) := by
  obtain ⟨D, hD, hb⟩ := exists_pair_bound h (show 2 * r < 4 * r by linarith only [hr])
  refine ⟨D,hD,?_⟩
  intro F G hF hG hf hg x hx
  obtain ⟨hi, he⟩ := shifted_first_moment h hf x
  rw [← he]
  exact hb _ G (shifted_local hF hx) hG hi hg

end StressTensor.IsingIII.WardCharge.Observable
end
