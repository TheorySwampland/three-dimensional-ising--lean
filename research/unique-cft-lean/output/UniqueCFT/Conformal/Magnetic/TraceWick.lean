module

public import UniqueCFT.Conformal.Magnetic.TraceLimit
public import UniqueCFT.Field.MomentDeterminationLaplace
import UniqueCFT.Analysis.Coupling.Positive
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Exponential moments of a nonnegative spatial test

Wick domination applies at each positive layer. Fatou's lemma passes
the exponential bound to the actual spatial trace, with the variance
of that trace and without any loss in the exponent.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel}

private theorem layer_exp (hμ : IsSubsequentialScalingLimit ν q a μ)
    {f : RealTest} (hf : HasCompactSupport ⇑f) (hp : ∀ x, 0 ≤ f x) (s : ℝ) :
    (∫ ω, Real.exp (s * ω f) ∂μ.toMeasure) ≤ Real.exp ((s * ‖vector hμ f‖)^2 / 2) := by
  have hc : HasCompactSupport ⇑(|s| • f) := hf.smul_left (f := fun _ => |s|)
  have hb := wick_moment_bound hμ (f := s • f) hc (fun x => by
    simp only [smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hp x), le_refl])
  have he := hb.integral_exp_le (continuous_eval_const _).measurable
    (fun n => integrable_test_pow hμ _ _) (fun n => by
      simpa only [mixedMoment, Fin.prod_const] using
        mixedMoment_eq_zero_of_odd hμ (show Odd (2*n+1) from ⟨n,rfl⟩) (fun _ => s • f))
  simp only [map_smul, smul_eq_mul, mul_pow, sq_abs, integral_const_mul] at he
  rw [mul_pow, Coupling.norm_sq_eq (vector_ae hμ f)]
  exact he

theorem Profile.limit_exp (P : Profile) (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K) {u : trials} (hu : ∀ x, 0 ≤ u.val x) (s : ℝ) :
    Integrable (fun ω => Real.exp (s * P.limit hμ u ω)) μ.toMeasure ∧
    (∫ ω, Real.exp (s * P.limit hμ u ω) ∂μ.toMeasure) ≤
      Real.exp ((s * ‖P.limit hμ u‖)^2 / 2) := by
  let f (n) := P.test u n
  let x := P.limit hμ u
  have ht := P.converges_radial hμ hK u
  obtain ⟨j,hj,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let b := fun n => Real.exp ((s * ‖vector hμ (f (j n))‖)^2 / 2)
  let F := fun n (ω : TemperedField) => Real.exp (s * ω (f (j n)))
  have hm n : Measurable (F n) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_eval_const _))).measurable
  have hi n : Integrable (F n) μ.toMeasure := by
    have hh := integrableExpSet_test hμ (P.test_compact u (j n))
    exact (show s ∈ ProbabilityTheory.integrableExpSet
      (fun ω : TemperedField => ω (f (j n))) μ.toMeasure by rw [show _ = Set.univ from hh]; trivial)
  have hb (n) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ.toMeasure) ≤ ENNReal.ofReal (b n) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (Eventually.of_forall fun _ =>
      (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal (layer_exp hμ (P.test_compact u _)
      (fun _ => mul_nonneg (P.nonneg _ _) (hu _)) s)
  have ht' : Tendsto b atTop (𝓝 (Real.exp ((s * ‖x‖)^2 / 2))) :=
    ((((ht.norm.comp hj.tendsto_atTop).const_mul s).pow 2).div_const 2).rexp
  have hl : (∫⁻ ω, ENNReal.ofReal (Real.exp (s * x ω)) ∂μ.toMeasure) ≤
      ENNReal.ofReal (Real.exp ((s * ‖x‖)^2 / 2)) := by
    refine le_trans ?_ ((lintegral_liminf_le (u := atTop)
      (fun n => (hm n).ennreal_ofReal)).trans
      ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq (ENNReal.tendsto_ofReal ht').liminf_eq))
    apply lintegral_mono_ae
    filter_upwards [he, ae_all_iff.mpr fun n => vector_ae hμ (f (j n))] with ω hω ha
    have hv : Tendsto (fun n => F n ω) atTop (𝓝 (Real.exp (s * x ω))) :=
      (hω.const_mul s).rexp.congr fun n => congrArg (fun t => Real.exp (s*t)) (ha n)
    exact (ENNReal.tendsto_ofReal hv).liminf_eq.ge
  have hp : 0 ≤ᵐ[μ.toMeasure] (fun ω => Real.exp (s * x ω)) :=
    Eventually.of_forall fun _ => (Real.exp_pos _).le
  have hI : Integrable (fun ω => Real.exp (s * x ω)) μ.toMeasure :=
    ⟨(Real.continuous_exp.measurable.comp
      (measurable_const.mul (Lp.stronglyMeasurable x).measurable)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hp,
    ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hl
  exact ⟨hI,hl⟩

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
