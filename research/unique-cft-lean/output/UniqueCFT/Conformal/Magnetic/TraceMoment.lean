module

public import UniqueCFT.Conformal.Magnetic.TraceWick
import UniqueCFT.Analysis.Coupling.Positive

/-! The Gaussian pairing inequality for every even moment of the
spatial magnetization. The parameter is the exact second moment of
the limiting trace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ENNReal

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} (hμ : IsSubsequentialScalingLimit ν q a μ)
    (hK : RepresentsSeparatedMoments μ K)

include hK

theorem limit_even (u : trials) (hu : ∀ x, 0 ≤ u.val x) (m : ℕ) :
    Integrable (fun ω => P.limit hμ u ω ^ (2*m)) μ.toMeasure ∧
    (∫ ω, P.limit hμ u ω ^ (2*m) ∂μ.toMeasure) ≤
      ((2*m).factorial : ℝ) / (2^m * (m.factorial : ℝ)) * (‖P.limit hμ u‖^2)^m := by
  let C : ℝ := ((2*m).factorial : ℝ) / (2^m * (m.factorial : ℝ))
  have hc : 0 ≤ C := by unfold C; positivity
  let x := P.limit hμ u
  have ht := P.converges_radial hμ hK u
  obtain ⟨j,hj,he⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  let F := fun n (ω : TemperedField) => ω (P.test u (j n)) ^ (2*m)
  have hi (n) : Integrable (F n) μ.toMeasure := integrable_test_pow hμ _ _
  have hb (n) : (∫⁻ ω, ENNReal.ofReal (F n ω) ∂μ.toMeasure) ≤
      ENNReal.ofReal (C * (‖vector hμ (P.test u (j n))‖^2)^m) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
      (Eventually.of_forall fun _ => Even.pow_nonneg (even_two_mul _) _),
      Coupling.norm_sq_eq (vector_ae hμ _)]
    have hp (y) : 0 ≤ P.test u (j n) y := mul_nonneg (P.nonneg _ _) (hu _)
    exact ENNReal.ofReal_le_ofReal (wick_moment_bound hμ (P.test_compact u (j n))
      (fun y => (abs_of_nonneg (hp y)).le) m)
  have ht' := (((ht.norm.comp hj.tendsto_atTop).pow 2).pow m).const_mul C
  have hl : (∫⁻ ω, ENNReal.ofReal (x ω ^ (2*m)) ∂μ.toMeasure) ≤
      ENNReal.ofReal (C * (‖x‖^2)^m) := by
    refine le_trans ?_ ((lintegral_liminf_le' (u := atTop)
      (fun n => (hi n).aemeasurable.ennreal_ofReal)).trans
      ((liminf_le_liminf (Eventually.of_forall hb)).trans_eq (ENNReal.tendsto_ofReal ht').liminf_eq))
    apply lintegral_mono_ae
    filter_upwards [he, ae_all_iff.mpr fun n => vector_ae hμ (P.test u (j n))] with ω hω ha
    have hv : Tendsto (fun n => F n ω) atTop (𝓝 (x ω ^ (2*m))) :=
      (hω.pow (2*m)).congr fun n => congrArg (· ^ (2*m)) (ha n)
    exact (ENNReal.tendsto_ofReal hv).liminf_eq.ge
  have hp : 0 ≤ᵐ[μ.toMeasure] (fun ω => x ω ^ (2*m)) :=
    Eventually.of_forall fun _ => Even.pow_nonneg (even_two_mul _) _
  have hI : Integrable (fun ω => x ω ^ (2*m)) μ.toMeasure :=
    ⟨((Lp.stronglyMeasurable x).measurable.pow_const _).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hI hp, ENNReal.ofReal_le_ofReal_iff
    (by positivity)] at hl
  exact ⟨hI,hl⟩

theorem limit_wick (u : trials) (hu : ∀ x, 0 ≤ u.val x) :
    HasWickMomentBound μ.toMeasure (P.limit hμ u) (‖P.limit hμ u‖^2) :=
  fun m => (P.limit_even hμ hK u hu m).2

end UniqueCFT.Diamond.Domain.Magnetic.Plane.Profile
end
