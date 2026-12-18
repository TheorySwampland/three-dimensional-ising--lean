module

public import StressTensor.Affine.Translation.Joint
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Exact fourth and eighth norms for the low-mode test. Neither
factor in the Hölder estimate needs to be independent of the other. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation
open Amplified (lowSplit)
open scoped ENNReal

private theorem holder : ENNReal.HolderTriple 8 8 4 := by
  rw [show (8:ℝ≥0∞) = 2*4 by norm_num]
  constructor
  rw [ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← two_mul,
    ENNReal.mul_inv_cancel_left (by norm_num) (by simp)]

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {u v : X → ℝ}

theorem product_four (hu : MemLp u 8 μ) (hv : MemLp v 8 μ) :
    MemLp (u*v) 4 μ ∧ lpNorm (u*v) 4 μ ≤ lpNorm u 8 μ * lpNorm v 8 μ := by
  let := holder
  refine ⟨hu.mul hv,?_⟩
  rw [← toReal_eLpNorm, ← toReal_eLpNorm, ← toReal_eLpNorm, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hu.eLpNorm_ne_top hv.eLpNorm_ne_top)
    (eLpNorm_smul_le_mul_eLpNorm hu.aestronglyMeasurable hv.aestronglyMeasurable)

theorem norm_four (hu : MemLp u 4 μ) :
    (∫ x, |u x|^4 ∂μ) = lpNorm u 4 μ ^ 4 := by
  have ht : (4:ℝ≥0∞).toReal = ((4:ℕ):ℝ) := by norm_num
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num) hu.aestronglyMeasurable,ht]
  simp only [Real.rpow_natCast, Real.norm_eq_abs]
  exact (Real.rpow_inv_natCast_pow (integral_nonneg (fun _ => by positivity))
    (by decide : 4 ≠ 0)).symm

variable {D : Finset Site} {κ : Type} [DecidableEq κ] {π : ↥D → κ}
    {ν : CriticalState} {b : Site → ℝ} {S : Finset ↥D}
    {V : Site → Point 2} {f : Sample D → ℝ} {d C R : ℝ}

theorem joint_four
    (hh : TestBound (lowSplit π) (prior ν D) (signal D b) (direction D b V 0)
      (masked D b S) d)
    (hu : L2Bound (Local.reportLaw (prior ν D) (masked D b S)) (score ν D b V 0) C)
    (hR : 0 < R) (hl : ReadsLow π S f) (hm : Measurable f) (hf : MemLp f 4 (law ν D)) :
    |∫ x, sampleScore ν b S V x * f x ∂law ν D| ≤ (R*d + C*R⁻¹) * lpNorm f 4 (law ν D) := by
  rcases (lpNorm_nonneg (f := f) (p := 4) (μ := law ν D)).eq_or_lt with h|h
  · have he : f =ᵐ[law ν D] 0 := (lpNorm_eq_zero hf (by norm_num)).mp h.symm
    have hz : (fun x => sampleScore ν b S V x * f x) =ᵐ[law ν D] (fun _ => 0) := by
      filter_upwards [he] with x hx
      rw [hx, Pi.zero_apply, mul_zero]
    rw [integral_congr_ae hz, integral_zero, abs_zero, ← h, mul_zero]
  have hi : IntegralBound (law ν D) (fun x => |f x|^4) ((1 * lpNorm f 4 (law ν D)^2)^2) := by
    refine ⟨?_,?_⟩
    · have hf' : MemLp f (↑(4:ℕ)) (law ν D) := by exact_mod_cast hf
      simpa only [Real.norm_eq_abs] using hf'.integrable_norm_pow'
    rw [norm_four hf, one_mul, ← pow_mul]
  have hz : L2Bound (law ν D) (f-f) (0*lpNorm f 4 (law ν D)) := by
    rw [sub_self, zero_mul]
    exact L2Bound.of_integral_le MemLp.zero le_rfl (by simp)
  simpa only [mul_one, mul_zero, add_zero] using
    joint_test hh hu h zero_le_one hR hl hm (hf.mono_exponent (by norm_num)) hi hz

end StressTensor.Affine.Translation
end

