module

public import UniqueCFT.Analysis.Modular.Resolvent
public import UniqueCFT.Analysis.Modular.ComplexCalculus
public import UniqueCFT.Analysis.Modular.Contour.Window
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Bounded realization of the Gaussian smoothing. The multiplier is
integrated before finding a bounded representative in the algebra. This
avoids any measurability requirement on a choice of representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open MeasureTheory Filter Complex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω ξ : E} {A : E →L[ℂ] E}

private def evaluate (N : VonNeumannAlgebra E) (x : E) :
    N.toStarSubalgebra →ₗ[ℂ] E where
  toFun B := B.val x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- A bounded vector on the commutant vacuum orbit has a bounded
representative in the original algebra. -/
theorem realize (h' : Cyclic M.commutant Ω) {C : ℝ} (hc : 0 ≤ C)
    (hb : ∀ B ∈ M.commutant, ‖B ξ‖ ≤ C * ‖B Ω‖) :
    ∃ T ∈ M, ‖T‖ ≤ C ∧ T Ω = ξ := by
  let e := evaluate M.commutant Ω
  let f := evaluate M.commutant ξ
  have hd : DenseRange e := h'
  have hh (X) : ‖f X‖ ≤ C * ‖e X‖ := hb X.val X.property
  let T := f.extendOfNorm e
  have he (X) : T (e X) = f X := LinearMap.extendOfNorm_eq hd ⟨C,hh⟩ X
  have he' (X) (hX : X ∈ M.commutant) : T (X Ω) = X ξ := he ⟨X,hX⟩
  refine ⟨T, ?_, LinearMap.opNorm_extendOfNorm_le hd hc hh, he' 1 (one_mem _)⟩
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro Y hY
  apply ContinuousLinearMap.ext
  have hu : (fun x => Y (T x)) = fun x => T (Y x) := by
    apply hd.equalizer (Y.continuous.comp T.continuous) (T.continuous.comp Y.continuous)
    funext X
    change Y (T (X.val Ω)) = T (Y (X.val Ω))
    rw [he' X.val X.property, ← mul_apply_eq_comp Y X.val, ← mul_apply_eq_comp Y X.val, he' _ (mul_mem hY X.property)]
  exact congrFun hu

/-- Each translated hyperbolic-secant kernel is the action of a
uniformly bounded element of the algebra on the vacuum. -/
theorem window_vector (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hA : A ∈ M) (ha : IsSelfAdjoint A) (u : ℝ) :
    ∃ X ∈ M, ‖X‖ ≤ ‖A‖ + 1 ∧ X Ω =
      lift (standard h h') (windowMap u) (A Ω) := by
  have ht : ContinuousOn (windowValue u) Axis := by
    unfold windowValue
    exact ContinuousOn.div (by fun_prop) (by fun_prop)
      (fun _ hs => (window_den_pos u hs).ne')
  have he : Real.exp (u / 2) ^ 2 = Real.exp u := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [lift_real _ ht (fun _ => rfl)]
  unfold windowValue
  simpa only [he] using resolvent_vector h h' hA ha (Real.exp_pos (u/2))

/-- The integral bound needed to represent a smoothed vacuum vector
is uniform on the whole commutant orbit. -/
theorem wave_bound_on_commutant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hA : A ∈ M) (ha : IsSelfAdjoint A) (z : ℂ) (B : E →L[ℂ] E) (hB : B ∈ M.commutant) :
    ‖B (lift (standard h h') (waveMap z) (A Ω))‖ ≤
      ((∫ u, ‖Contour.weight z u‖) * (‖A‖ + 1)) * ‖B Ω‖ := by
  let S := standard h h'
  let W := (B.comp (ContinuousLinearMap.apply ℂ E (A Ω))).comp (liftLinear S)
  change ‖W (waveMap z)‖ ≤ _
  rw [← integral_windowMap, ← W.integral_comp_comm (integrable_windowMap z),
    ← integral_mul_const, ← integral_mul_const]
  refine norm_integral_le_of_norm_le
    (((Contour.weight_integrable z).norm.mul_const _).mul_const _) ?_
  filter_upwards with u
  rw [map_smul, norm_smul, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  obtain ⟨X,hX,hb,he⟩ := window_vector h h' hA ha u
  change ‖B (lift (standard h h') (windowMap u) (A Ω))‖ ≤ _
  rw [← he, ← mul_apply_eq_comp, ← VonNeumannAlgebra.mem_commutant_iff.mp hB X hX,
    mul_apply_eq_comp]
  exact X.le_of_opNorm_le hb _

/-- Existence of the full complex family of bounded representatives
with the quantitative strip estimate reduced to the contour weight. -/
theorem wave_representative (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hA : A ∈ M) (ha : IsSelfAdjoint A) (z : ℂ) :
    ∃ X ∈ M, ‖X‖ ≤ (∫ u, ‖Contour.weight z u‖) * (‖A‖ + 1) ∧
      X Ω = lift (standard h h') (waveMap z) (A Ω) :=
  realize h' (mul_nonneg (integral_nonneg fun _ => norm_nonneg _) (by positivity))
    (wave_bound_on_commutant h h' hA ha z)

end UniqueCFT.Modular
end
