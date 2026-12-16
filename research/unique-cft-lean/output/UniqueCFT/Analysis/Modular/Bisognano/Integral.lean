module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Smooth and holomorphic parameter integrals over a fixed compact set

The compact integration domain is in the physical variables. Frequencies
and complex boost time remain parameters, even at a real edge where the
integrand has no exponential damping.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex MeasureTheory Filter
open scoped ContDiff Topology

variable {X E : Type*} {P : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasureSpace X] [BorelSpace X] [IsLocallyFiniteMeasure (volume : Measure X)]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set X}

omit [IsLocallyFiniteMeasure (volume : Measure X)] [BorelSpace X]
    [MeasureSpace X] [CompleteSpace E] in
theorem smooth_left_derivative {F : P → X → E} (hf : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun q : P × X => fderiv ℝ (fun p => F p q.2) q.1) := by
  have he : ContDiffOn ℝ (∞ + 1) F.uncurry (Set.univ ×ˢ Set.univ) :=
    hf.contDiffOn.of_le (by simp)
  simpa only [Set.univ_prod_univ, contDiffOn_univ] using
    he.fderiv_left (n := ∞) isOpen_univ

omit [CompleteSpace E] in
theorem compact_hasFDerivAt (hk : IsCompact K) {F : P → X → E}
    (hf : ContDiff ℝ ∞ F.uncurry) (p : P) :
    HasFDerivAt (fun q => ∫ x in K, F q x)
      (∫ x in K, fderiv ℝ (fun q => F q x) p) p :=
  hasFDerivAt_integral_of_contDiffOn (f := F) univ_mem hk hk.measure_lt_top.ne
    (Set.Subset.refl _) (hf.of_le (by simp)).contDiffOn

omit [CompleteSpace E] in
theorem compact_smooth (hk : IsCompact K) {F : P → X → E}
    (hf : ContDiff ℝ ∞ F.uncurry) :
    ContDiff ℝ ∞ (fun p => ∫ x in K, F p x) := by
  apply contDiff_infty.mpr
  intro n
  induction n generalizing E with
  | zero =>
    simpa using (show Continuous (fun p => ∫ x in K, F p x) from
      continuous_iff_continuousAt.mpr fun p => (compact_hasFDerivAt hk hf p).continuousAt)
  | succ n ih =>
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun p => (compact_hasFDerivAt hk hf p).differentiableAt,
      fun hn => by simp at hn, ?_⟩
    have he : fderiv ℝ (fun p => ∫ x in K, F p x) =
        fun p => ∫ x in K, fderiv ℝ (fun q => F q x) p :=
      funext fun p => (compact_hasFDerivAt hk hf p).fderiv
    rw [he]
    exact ih (F := fun p x => fderiv ℝ (fun q => F q x) p) (smooth_left_derivative hf)

omit [CompleteSpace E] in
theorem compact_derivative (hk : IsCompact K) {F : P → X → E}
    (hf : ContDiff ℝ ∞ F.uncurry) (p v : P) :
    fderiv ℝ (fun q => ∫ x in K, F q x) p v =
      ∫ x in K, fderiv ℝ (fun q => F q x) p v := by
  have hc : Continuous (fun x => fderiv ℝ (fun q => F q x) p) :=
    (smooth_left_derivative hf).continuous.comp (continuous_const.prodMk continuous_id)
  rw [(compact_hasFDerivAt hk hf p).fderiv,
    ContinuousLinearMap.integral_apply (hc.continuousOn.integrableOn_compact hk)]

theorem compact_entire (hk : IsCompact K) {F : ℂ → X → ℂ}
    (hf : ContDiff ℝ ∞ F.uncurry) (hd : ∀ x, Differentiable ℂ (fun z => F z x)) :
    Differentiable ℂ (fun z => ∫ x in K, F z x) := by
  have hc : Continuous (fun q : ℂ × X => fderiv ℂ (fun z => F z q.2) q.1) := by
    have he : (fun q : ℂ × X => fderiv ℂ (fun z => F z q.2) q.1) =
        fun q => (fderiv ℝ (fun z => F z q.2) q.1 1) • (ContinuousLinearMap.id ℂ ℂ) := by
      funext q
      rw [(hd q.2 q.1).fderiv_restrictScalars ℝ]
      apply ContinuousLinearMap.ext
      intro z
      change _ = fderiv ℂ (fun z => F z q.2) q.1 1 * z
      rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
    rw [he]
    exact ((smooth_left_derivative hf).continuous.clm_apply continuous_const).smul continuous_const
  intro z
  exact (hasFDerivAt_integral_of_continuousOn_fderiv_of_t2Space
    (F := F) univ_mem hk hk.measure_lt_top.ne (Set.Subset.refl _)
    hf.continuous.continuousOn (fun x _ => (hd x).differentiableOn)
    hc.continuousOn).differentiableAt

end UniqueCFT.Modular.Bisognano
end
