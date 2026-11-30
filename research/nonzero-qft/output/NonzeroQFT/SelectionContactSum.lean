module

public import NonzeroQFT.SelectionGibbs
public import NonzeroQFT.SelectionMoment

/-! Lower bounds for the lattice second moment of a test with a plateau. -/

@[expose] public section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open MeasureTheory
open scoped BigOperators

/-- The second moment controls the susceptibility of displacements covered by the plateau. -/
theorem CriticalState.susceptibility_le_raw_secondMoment_of_test (ν : CriticalState) (L : ℕ)
    {f : RealTest} (hfc : HasCompactSupport f) (hf : ∀ z, 0 ≤ f z) (N : ℕ) (hN : 0 < N)
    (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (ht : ∀ x ∈ box N, f (latticePoint (N : ℝ)⁻¹ x) = 1 ∧
      ∀ h ∈ box (L * N), f (latticePoint (N : ℝ)⁻¹ (x + h)) = 1) :
    ((N : ℝ)⁻¹) ^ 3 * boxSusceptibility ν (L * N) ≤
      ∫ σ, (rawMagnetization (N : ℝ)⁻¹ σ f) ^ 2 ∂ν.val.toMeasure := by
  let a := (N : ℝ)⁻¹
  have hNpos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have ha : 0 < a := inv_pos.mpr hNpos
  have hsum : (∑ h ∈ box (L * N), ∑ x ∈ box N,
      f (latticePoint a x) * f (latticePoint a (x + h)) * spinCorrelation ν h) =
      ((box N).card : ℝ) * boxSusceptibility ν (L * N) := by
    rw [boxSusceptibility, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h hh => ?_
    calc
      _ = ∑ _x ∈ box N, spinCorrelation ν h :=
        Finset.sum_congr rfl fun x hx => by rw [(ht x hx).1, (ht x hx).2 h hh, one_mul, one_mul]
      _ = _ := by simp
  have hraw := rawMagnetization_product_sum_le ha hm (spinCorrelation ν) ν.correlate
    ν.spinCorrelation_nonneg hfc hfc hf hf (box N) (box (L * N))
  rw [hsum] at hraw
  have hI : (Finset.Icc (-(N : ℤ)) (N : ℤ)).card = 2 * N + 1 := by
    rw [Int.card_Icc]
    omega
  have hcard : (box N).card = (2 * N + 1) ^ 3 := by simp [box, hI]
  have hsize : (N : ℝ) ^ 3 ≤ ((box N).card : ℝ) := by
    rw [hcard]
    push_cast
    gcongr
    linarith
  have hχ : 0 ≤ boxSusceptibility ν (L * N) :=
    Finset.sum_nonneg fun x _ => ν.spinCorrelation_nonneg x
  change a ^ 3 * boxSusceptibility ν (L * N) ≤ _
  calc
    _ = a ^ 6 * ((N : ℝ) ^ 3 * boxSusceptibility ν (L * N)) := by
      dsimp [a]
      field_simp [hNpos.ne']
    _ ≤ a ^ 6 * (((box N).card : ℝ) * boxSusceptibility ν (L * N)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsize hχ) (pow_nonneg ha.le _)
    _ ≤ _ := by simpa only [pow_two] using hraw

end ConstructiveQFT.Model.Ising3D.ScalingLimit
