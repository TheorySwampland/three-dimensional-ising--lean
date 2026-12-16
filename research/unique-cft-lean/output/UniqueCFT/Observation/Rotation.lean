module

public import UniqueCFT.Observation.Gaussian
import Mathlib.Tactic.Ring

/-!
Rotation of two independent, standard Gaussian vectors.  The first component is the
interpolating path and the second its velocity.  Their independence persists at
each time, including in dimension zero.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Gaussian

open MeasureTheory ProbabilityTheory Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Position and velocity of the Gaussian interpolation. -/
def rotation (u : ℝ) : E × E →L[ℝ] E × E :=
  let a := ContinuousLinearMap.fst ℝ E E
  let b := ContinuousLinearMap.snd ℝ E E
  (cos u • a + sin u • b).prod ((-sin u) • a + cos u • b)

theorem rotation_apply (u : ℝ) (z : E × E) :
    rotation u z =
      (cos u • z.1 + sin u • z.2, (-sin u) • z.1 + cos u • z.2) := rfl

theorem continuous_rotation : Continuous (fun z : ℝ × (E × E) => rotation z.1 z.2) := by
  simp only [rotation_apply]
  fun_prop

theorem rotation_start (z : E × E) : (rotation 0 z).1 = z.1 := by
  simp [rotation_apply]

theorem rotation_end (z : E × E) : (rotation (π / 2) z).1 = z.2 := by
  simp [rotation_apply]

theorem hasDerivAt_rotation_fst (z : E × E) (u : ℝ) :
    HasDerivAt (fun t => (rotation t z).1) (rotation u z).2 u := by
  simpa only [rotation_apply, Pi.add_def] using
    ((hasDerivAt_cos u).smul_const z.1).add ((hasDerivAt_sin u).smul_const z.2)

private theorem norm_sq_rotation (x y : E) (u : ℝ) :
    ‖cos u • x + (-sin u) • y‖ ^ 2 + ‖sin u • x + cos u • y‖ ^ 2 =
      ‖x‖ ^ 2 + ‖y‖ ^ 2 := by
  simp only [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right]
  linear_combination (‖x‖ ^ 2 + ‖y‖ ^ 2) * sin_sq_add_cos_sq u

variable [FiniteDimensional ℝ E]

private theorem norm_sq_rotation_dual (A B : StrongDual ℝ E) (u : ℝ) :
    ‖cos u • A + (-sin u) • B‖ ^ 2 + ‖sin u • A + cos u • B‖ ^ 2 =
      ‖A‖ ^ 2 + ‖B‖ ^ 2 := by
  let D := (InnerProductSpace.toDual ℝ E).symm
  rw [← D.norm_map (cos u • A + (-sin u) • B), ← D.norm_map (sin u • A + cos u • B),
    ← D.norm_map A, ← D.norm_map B]
  simp only [map_add, map_smul]
  exact norm_sq_rotation _ _ _

variable [MeasurableSpace E] [BorelSpace E]

/-- At each time the position and velocity are again independent standard Gaussians. -/
theorem rotation_preserving (u : ℝ) :
    MeasurePreserving (rotation u) ((stdGaussian E).prod (stdGaussian E))
      ((stdGaussian E).prod (stdGaussian E)) := by
  refine ⟨(rotation u).continuous.measurable, Measure.ext_of_charFunDual ?_⟩
  funext L
  let A := L.comp (ContinuousLinearMap.inl ℝ E E)
  let B := L.comp (ContinuousLinearMap.inr ℝ E E)
  have he (x : E) (c s : ℝ) : L (c • x, s • x) = c • A x + s • B x := by
    have hp : (c • x, s • x) = c • (x, (0 : E)) + s • ((0 : E), x) := by
      ext <;> simp
    rw [hp, map_add, map_smul, map_smul]
    rfl
  have ha : (L.comp (rotation u)).comp (ContinuousLinearMap.inl ℝ E E) =
      cos u • A + (-sin u) • B := by
    ext x
    simpa [rotation_apply] using he x (cos u) (-sin u)
  have hb : (L.comp (rotation u)).comp (ContinuousLinearMap.inr ℝ E E) =
      sin u • A + cos u • B := by
    ext x
    simpa [rotation_apply] using he x (sin u) (cos u)
  rw [charFunDual_map, charFunDual_prod, charFunDual_prod, ha, hb]
  simp only [charFunDual_stdGaussian, ← Complex.exp_add]
  congr 1
  have h := congrArg Complex.ofReal (norm_sq_rotation_dual A B u)
  simp only [Complex.ofReal_add, Complex.ofReal_pow] at h
  change _ = -(‖A‖ : ℂ) ^ 2 / 2 + -(‖B‖ : ℂ) ^ 2 / 2
  linear_combination -h / 2

end UniqueCFT.Observation.Gaussian
end
