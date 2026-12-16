module

public import UniqueCFT.Observation.Gaussian
import Mathlib.Tactic.Ring

/-! Splitting a Gaussian observation into two orthogonal pieces. A choice of
the splitting is an isometry to the Hilbert product. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory WithLp

variable {E B F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup B] [InnerProductSpace ℝ B]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Exterior and interior reports in their own coordinates. -/
def split (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (y : E) : B × F := ofLp (L y)

theorem kernel_split (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) (v y : E) :
    kernel v y = kernel (split L v).1 (split L y).1 * kernel (split L v).2 (split L y).2 := by
  unfold kernel split
  rw [← L.inner_map_map v y, ← L.norm_map v, prod_inner_apply, prod_norm_sq_eq_of_L2,
    ← Real.exp_add]
  simp only [ofLp_fst, ofLp_snd]
  congr 1
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [FiniteDimensional ℝ B] [MeasurableSpace B] [BorelSpace B]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]

theorem measurePreserving_split (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) :
    MeasurePreserving (split L) (stdGaussian E) ((stdGaussian B).prod (stdGaussian F)) := by
  have := FiniteDimensional.completeSpace ℝ B
  have := FiniteDimensional.completeSpace ℝ F
  have hm : Measurable (split L) :=
    (MeasurableEquiv.toLp 2 (B × F)).symm.measurable.comp L.continuous.measurable
  refine ⟨hm, charFun_eq_prod_iff.mp fun t => ?_⟩
  rw [← MeasurableEquiv.coe_toLp, Measure.map_map (MeasurableEquiv.toLp 2 (B × F)).measurable hm]
  change charFun ((stdGaussian E).map L) t = _
  rw [stdGaussian_map, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add, ← Complex.ofReal_pow, prod_norm_sq_eq_of_L2]
  simp only [ofLp_fst, ofLp_snd, Complex.ofReal_add, Complex.ofReal_pow]
  congr 1
  ring

theorem measurePreserving_split_fst (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) :
    MeasurePreserving (fun y => (split L y).1) (stdGaussian E) (stdGaussian B) :=
  measurePreserving_fst.comp (measurePreserving_split L)

theorem measurePreserving_split_snd (L : E ≃ₗᵢ[ℝ] WithLp 2 (B × F)) :
    MeasurePreserving (fun y => (split L y).2) (stdGaussian E) (stdGaussian F) :=
  measurePreserving_snd.comp (measurePreserving_split L)

end UniqueCFT.Observation.Gaussian
end
