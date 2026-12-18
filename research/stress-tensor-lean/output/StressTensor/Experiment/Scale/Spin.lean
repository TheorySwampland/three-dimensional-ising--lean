module

public import StressTensor.Experiment.Scale.Factor
public import StressTensor.Agreement.Expansion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact translation and dilation of the unsmoothed spin magnetization.
No assumption on separation, positivity, or support of the tests is used
in the algebraic identities. -/

@[expose] public section
noncomputable section
namespace StressTensor.Experiment.Scale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open StressTensor.Lower.Radial (transport transport_apply)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rawMagnetization_apply_eq_tsum)
open scoped Topology

variable {m : ℕ} {r a : ℝ} {f : Fin m → RealTest}

theorem magnetization_tsum (ha : 0 < a) (σ : SpinConfiguration) (g : RealTest) :
    rawMagnetization a σ g = ∑' y, a^3 * spinValue σ y * g (latticePoint a y) :=
  rawMagnetization_apply_eq_tsum ha σ g

theorem move_point (a : ℝ) (hr : 0 < r) (x o : Site) :
    latticePoint a (x+o) = r • latticePoint (a/r) x + latticePoint a o := by
  ext i
  simp only [latticePoint, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add]
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hr.ne']

theorem raw_magnetic (Δ : ℝ) (o : Site) (ha : 0 < a) (hr : 0 < r)
    (g : RealTest) (σ : SpinConfiguration) :
    rawMagnetization a (fun x => σ (x + -o)) g =
      r ^ Δ * rawMagnetization (a/r) σ (transport Δ (latticePoint a o) r g) := by
  rw [magnetization_tsum ha, magnetization_tsum (div_pos ha hr),
    ← (Equiv.addRight o).tsum_eq (fun x => a^3 * spinValue (fun y => σ (y + -o)) x *
      g (latticePoint a x)), ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  have hi : spinValue (fun y => σ (y + -o)) (x+o) = spinValue σ x := by
    simp [spinValue]
  change a^3 * spinValue (fun y => σ (y + -o)) (x+o) * g (latticePoint a (x+o)) = _
  rw [hi, move_point a hr, transport_apply Δ _ hr, Real.rpow_sub hr, Real.rpow_ofNat]
  have hp := Real.rpow_pos_of_pos hr Δ
  field_simp

theorem shift_magnetic (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (Δ : ℝ) (o : Site) (ha : 0 < a) (hr : 0 < r) (σ : SpinConfiguration) :
    shiftReading (-o) (Unit.magnetic z f a⁻¹) σ =
      factor z Δ r a ^ m * Unit.magnetic z
        (fun i => transport Δ (latticePoint a o) r (f i)) (a/r)⁻¹ σ := by
  simp only [shiftReading, Unit.magnetic, inv_inv]
  have he : factor z Δ r a ^ m = ∏ _ : Fin m, factor z Δ r a := by simp
  rw [he, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [raw_magnetic Δ o ha hr, factor]
  have hz := (z (a/r)).property
  field_simp

theorem magnetic_dilate (z : ℝ → NormalizationFactor) (f : Fin m → RealTest)
    (Δ : ℝ) (o : Site) (ha : 0 < a) (hr : 0 < r) (σ : SpinConfiguration) :
    Unit.magnetic z f a⁻¹ σ =
      factor z Δ r a ^ m * shiftReading o (Unit.magnetic z
        (fun i => transport Δ (latticePoint a o) r (f i)) (a/r)⁻¹) σ := by
  simpa only [shiftReading, neg_add_cancel_right] using
    shift_magnetic z f Δ o ha hr (fun x => σ (x+o))

/-- Compact support puts the magnetic product on a finite spin cylinder,
which also allows use of the local projection estimates. -/
theorem magnetic_local (z : ℝ → NormalizationFactor) (hf : IsCompactFamily f) (ha : 0 < a) :
    ∃ S : Finset Site, SpinLocal S (Unit.magnetic z f a⁻¹) := by
  classical
  obtain ⟨S,hS⟩ := Agreement.finite_magnetic ha hf
  refine ⟨Finset.univ.biUnion S,?_⟩
  intro σ τ h
  simp only [Unit.magnetic, inv_inv, magnetization_tsum ha]
  refine Finset.prod_congr rfl fun i hi => congrArg ((z a:ℝ) * ·) (tsum_congr fun y => ?_)
  by_cases hy : y ∈ S i
  · simp only [spinValue, h y (Finset.mem_biUnion.mpr ⟨i,hi,hy⟩)]
  simp only [hS i y hy,mul_zero]

end StressTensor.Experiment.Scale
end
