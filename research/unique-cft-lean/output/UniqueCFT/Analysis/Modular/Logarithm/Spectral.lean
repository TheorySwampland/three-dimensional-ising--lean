module

public import UniqueCFT.Analysis.Modular.Logarithm.Basic
public import UniqueCFT.Analysis.Modular.Gaussian.Orbit
public import OSReconstruction.vNA.Spectral.ComplexSemigroup
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! Scalar spectral measure of the bounded transform. The low-window
approximations converge strongly to the identity and exclude the two
endpoints, so both logarithmic singularities have measure zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Logarithm

open MeasureTheory Set Filter Complex
open scoped Topology InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E) (x : E)

/-- The real spectrum carries the diagonal measure at x. -/
def spectral : Measure (spectrum ℝ (transform S)) :=
  ContinuousLinearMap.selfAdjointSpectralMeasureDiagonal (transform S)
    (transform_selfAdjoint S) x

instance finite_spectral : IsFiniteMeasure (spectral S x) := by
  unfold spectral ContinuousLinearMap.selfAdjointSpectralMeasureDiagonal
  infer_instance

theorem inner_real_cfc {f : ℝ → ℝ} (hf : ContinuousOn f Axis) :
    ⟪x, cfc f (transform S) x⟫_ℂ = ((∫ s, f s.val ∂spectral S x : ℝ) : ℂ) :=
  (ContinuousLinearMap.inner_cfc_eq_ofReal_integral _ (transform_selfAdjoint S) x f
    (hf.mono (spectrum_transform S))).trans integral_ofReal

theorem re_inner_real_cfc {f : ℝ → ℝ} (hf : ContinuousOn f Axis) :
    (⟪x, cfc f (transform S) x⟫_ℂ).re = ∫ s, f s.val ∂spectral S x := by
  rw [inner_real_cfc S x hf, ofReal_re]

theorem spectral_mass : (spectral S x).real univ = ‖x‖ ^ 2 := by
  have hu := re_inner_real_cfc S x (f := 1) (by fun_prop)
  rw [cfc_one ℝ _ (transform_selfAdjoint S), one_apply_eq_self,
    show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at hu
  simpa using hu.symm

theorem spectral_integrable {f : ℝ → ℝ} (hf : ContinuousOn f Axis) :
    Integrable (fun s => f s.val) (spectral S x) :=
  (hf.mono (spectrum_transform S)).domRestrict.integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem spectral_interior : ∀ᵐ s ∂spectral S x, 0 < s.val ∧ s.val < 1 := by
  let bad := {s : spectrum ℝ (transform S) | ¬(0 < s.val ∧ s.val < 1)}
  have hm : MeasurableSet bad :=
    (measurableSet_Ioo.preimage (measurable_subtypeVal (p := fun s => s ∈ spectrum ℝ (transform S)))).compl
  have he (n : ℕ) : (spectral S x).real bad ≤ ‖x‖ ^ 2 - (⟪x, low S n x⟫_ℂ).re := by
    rw [low, re_inner_real_cfc S x (middle_continuous n).continuousOn, ← spectral_mass S x]
    have hconst (A : Set (spectrum ℝ (transform S))) :
        (∫ _ in A, (1 : ℝ) ∂spectral S x) = (spectral S x).real A := by simp
    rw [← hconst bad, ← hconst univ, setIntegral_univ, ← integral_indicator hm,
      ← integral_sub (integrable_const _) (spectral_integrable S x (middle_continuous n).continuousOn)]
    refine integral_mono_of_nonneg (ae_of_all _ fun s => indicator_nonneg (fun _ _ => zero_le_one) s)
      ((integrable_const _).sub (spectral_integrable S x (middle_continuous n).continuousOn)) ?_
    filter_upwards with s
    by_cases hs : s ∈ bad
    · have hzero : middle n s.val = 0 := by
        by_contra hn
        obtain ⟨h₁, h₂⟩ := middle_support hn
        exact hs ⟨(threshold_pos n).trans h₁, by linarith [threshold_pos n]⟩
      rw [indicator_of_mem hs, hzero, sub_zero]
    · rw [indicator_of_notMem hs]
      exact sub_nonneg.mpr (middle_mem _ _).2
  have ht : Tendsto (fun n => ‖x‖ ^ 2 - (⟪x, low S n x⟫_ℂ).re) atTop (𝓝 0) := by
    have hu := (Complex.continuous_re.tendsto _).comp
      ((tendsto_const_nhds (x := x)).inner (𝕜 := ℂ) (low_tendsto S x))
    rw [show (⟪x, x⟫_ℂ).re = ‖x‖ ^ 2 from inner_self_eq_norm_sq (𝕜 := ℂ) x] at hu
    rw [← sub_self (‖x‖ ^ 2)]
    exact hu.const_sub (‖x‖ ^ 2)
  have hz : (spectral S x).real bad = 0 :=
    le_antisymm (ge_of_tendsto' ht he) ENNReal.toReal_nonneg
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hz)

end UniqueCFT.Modular.Logarithm
end
