module

public import StressTensor.IsingIII.Covariance.Cell
public import StressTensor.IsingIII.Covariance.Majorant
public import StressTensor.IsingIII.Covariance.Summable
import StressTensor.Agreement.Cell
import StressTensor.ThreePoint.Weight
import UniqueCFT.Analysis.HarmonicProfile

/-! Absolute summability and a uniform physical-space bound for a
lattice kernel with inverse-sixth-power decay tested against a function
vanishing to fourth order and growing at most quadratically. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {g : Site → ℝ} {f : Point 2 → ℝ} {B M a : ℝ}

theorem lattice_radius (ha : 0 < a) (z : Site) :
    radius (latticePoint a z) = a * radius (latticePoint 1 z) := by
  have he : latticePoint a z = a • latticePoint 1 z := by
    ext i
    simp [latticePoint]
  rw [he, ThreePoint.scaled_radius ha]

/-- The quadratic growth estimate suffices for the absolute lattice sum. -/
theorem summable_sample (hg : ∃ B : ℝ, 0 < B ∧ ∀ z : Site,
      |g z| ≤ B / (1 + radius (latticePoint 1 z)) ^ 6)
    (hM : 0 < M) (hf : ∀ x, |f x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2))
    (ha : 0 < a) :
    Summable (fun z : Site => |g z * f (latticePoint a z)|) := by
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) ?_
    ((weighted_of_decay hg).mul_left (M * (1 + a ^ 2)))
  intro z
  have hb := (hf (latticePoint a z)).trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hM.le)
  rw [lattice_radius ha] at hb
  have he : 1 + (a * radius (latticePoint 1 z)) ^ 2 ≤
      (1 + a ^ 2) * (1 + radius (latticePoint 1 z) ^ 2) := by
    nlinarith only [sq_nonneg a, sq_nonneg (radius (latticePoint 1 z))]
  rw [abs_mul, mul_comm, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (hb.trans ((mul_le_mul_of_nonneg_left he hM.le).trans_eq (mul_assoc _ _ _).symm))
    (abs_nonneg _)

/-- Extend the scaled lattice product as a constant on each nearest-site cube. -/
def scaledSample (g : Site → ℝ) (f : Point 2 → ℝ) (a : ℝ) (x : Point 2) : ℝ :=
  g (roundSite a x) / a ^ 6 * f (latticePoint a (roundSite a x))

theorem integral_scaledSample (ha : 0 < a)
    (hs : Summable (fun z : Site => |g z * f (latticePoint a z)|)) :
    Integrable (scaledSample g f a) volume ∧
      (∫ x, scaledSample g f a x) = (a ^ 3)⁻¹ * ∑' z, g z * f (latticePoint a z) := by
  have h : Summable (fun z : Site => |g z / a ^ 6 * f (latticePoint a z)|) := by
    simpa only [div_mul_eq_mul_div, abs_div, abs_of_pos (pow_pos ha 6)] using hs.div_const (a ^ 6)
  obtain ⟨hi, he⟩ := integral_roundSite ha (fun z => g z / a ^ 6 * f (latticePoint a z)) h
  refine ⟨hi, he.trans ?_⟩
  simp only [div_mul_eq_mul_div, tsum_div_const]
  field_simp

/-- The added mesh in the rescaled denominator controls the rounding
error even for points whose nearest site is the origin. -/
theorem scaledSample_bound (hB : 0 < B)
    (hg : ∀ z : Site, |g z| ≤ B / (1 + radius (latticePoint 1 z)) ^ 6)
    (hM : 0 < M) (hf : ∀ x, |f x| ≤ M * min (radius x ^ 4) (1 + radius x ^ 2))
    (ha : 0 < a) {x : Point 2} (hx : x ≠ 0) :
    ‖scaledSample g f a x‖ ≤ B * M * majorant x := by
  let z := roundSite a x
  let y := latticePoint a z
  have hr : 0 ≤ radius y := Real.sqrt_nonneg _
  have hd : ‖y - x‖ ≤ a / 2 :=
    (norm_fst_le _).trans (Agreement.locate_bound (m := 0) ha (x, 0))
  have hx' : ‖x‖ ≤ a + radius y := by
    have hu := norm_le_norm_sub_add x y
    rw [norm_sub_rev] at hu
    linarith only [hu, hd, ha, UniqueCFT.norm_le_euclidean_radius y]
  have he : |g z / a ^ 6| ≤ B / (a + radius y) ^ 6 := by
    rw [abs_div, abs_of_pos (pow_pos ha _)]
    refine (div_le_div_of_nonneg_right (hg z) (pow_nonneg ha.le _)).trans_eq ?_
    have hy : a + radius y = (1 + radius (latticePoint 1 z)) * a := by
      rw [show radius y = _ from lattice_radius ha z]
      ring
    rw [hy, mul_pow, div_mul_eq_div_div]
  rw [Real.norm_eq_abs, scaledSample, abs_mul]
  refine (mul_le_mul he (hf y) (abs_nonneg _) (by positivity)).trans ?_
  calc
    _ = B * M * (min (radius y ^ 4) (1 + radius y ^ 2) / (a + radius y) ^ 6) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (le_majorant hx hr (le_add_of_nonneg_left ha.le) hx') (by positivity)

end StressTensor.IsingIII.Covariance
end
