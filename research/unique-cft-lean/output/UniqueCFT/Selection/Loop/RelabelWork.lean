module

public import UniqueCFT.Selection.Loop.Support
public import UniqueCFT.Geometry.LoopSine

/-! A quiet endpoint pays the work on both radius pairs. For the
inner pair, first test the work against the uniform label square,
then use the contraction of the inverse log-label map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter Real Set UniqueCFT.Geometry
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} {Q : AngularProbe P Ω}
    {T k : ℕ → ℕ} {Z : ℕ → MotionPoint → ℝ} {A q c : ℝ} {t : ℕ → ℝ}

theorem flat_nonneg (Q : AngularProbe P Ω) (u : ℝ) {W : MotionPoint → ℝ}
    (hm : Measurable W) (hn : ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ W z) :
    ∀ᵐ z ∂Q.flatLaw u, 0 ≤ W (motionProjection Q.β z) := by
  have := Q.probability
  apply (ae_map_iff Q.angle.projection.aemeasurable (measurableSet_le measurable_const hm)).mp
  rw [flatLaw, Q.angle.pushforward (Loop.flat_density Q.physical)]
  exact (withDensity_absolutelyContinuous _ _).ae_le hn

theorem relabel_integral (hs : Q.innerSupport) {u : ℝ} {W : MotionPoint → ℝ}
    (hm : Measurable W) (hn : ∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ W z)
    (hi : Integrable (W ∘ motionProjection Q.β) (Q.flatLaw u)) :
    let ρ := physicalLaw P.a P.b Q.φ Q.χ u Q.μ
    Integrable (fun z => |W (motionProjection Q.β (relabel z))|) ρ ∧
      (∫ z, |W (motionProjection Q.β (relabel z))| ∂ρ) ≤
        Q.labelBound * ∫ z, W (motionProjection Q.β z) ∂Q.flatLaw u := by
  let ρ := physicalLaw P.a P.b Q.φ Q.χ u Q.μ
  let f := fun z => |W (motionProjection Q.β z)|
  have hf : Measurable f := continuous_abs.measurable.comp (hm.comp Q.angle.projection)
  have h₁ := Q.relabel_law hs u
  have h₂ : Integrable f (ENNReal.ofReal Q.labelBound • Q.flatLaw u) :=
    hi.abs.smul_measure ENNReal.ofReal_ne_top
  have h₃ := h₂.mono_measure h₁
  have he : (∫ z, f z ∂Q.flatLaw u) = ∫ z, W (motionProjection Q.β z) ∂Q.flatLaw u :=
    integral_congr_ae ((Q.flat_nonneg u hm hn).mono fun _ hz => abs_of_nonneg hz)
  refine ⟨h₃.comp_measurable measurable_relabel, ?_⟩
  change (∫ z, f (relabel z) ∂ρ) ≤ _
  rw [← integral_map measurable_relabel.aemeasurable hf.aestronglyMeasurable]
  apply (integral_mono_measure h₁ (Eventually.of_forall fun _ => abs_nonneg _) h₂).trans_eq
  rw [integral_smul_measure, ENNReal.toReal_ofReal Q.physical.label.nonneg, smul_eq_mul, he]

theorem Endpoint.inner_work (he : Q.Endpoint T Z k t) (hw : WorkControl P T A q c Z)
    (hs : Q.innerSupport) :
    TestedNull iteratedTail (Q.law t)
      (fun ij z => |Z ij.1 (motionProjection Q.β (relabel z))|) := by
  have := Q.probability
  have hm : ∀ᶠ ij in iteratedTail, Measurable (Z ij.1) ∧
      (∀ᵐ z ∂motionLaw P.a P.b, 0 ≤ Z ij.1 z) ∧
      Integrable (workWeight P.α P.p (t ij.2) (Z ij.1)) (motionLaw P.a P.b) := by
    apply eventually_curry_iff.mpr
    filter_upwards [hw.measurable, hw.nonneg, hw.finite] with i hi hn hf
    filter_upwards [he.time.eventually (eventually_ge_atTop (T i : ℝ))] with j hj
    exact ⟨hi,hn,hf _ hj⟩
  obtain ⟨hi,hlim⟩ := Q.angle.work_tendsto (l := iteratedTail) (W := fun ij => Z ij.1)
    (t := fun ij => t ij.2) (Loop.flat_density Q.physical) P.density.pos hw.exponent P.kernel
    hm he.reference
  have hv := (hm.and hi).mono fun _ hj => relabel_integral hs hj.1.1 hj.1.2.1 hj.2
  have ht := hlim.const_mul Q.labelBound
  rw [mul_zero] at ht
  exact ⟨hv.mono fun _ h => h.1,
    squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ => abs_nonneg _)
      (hv.mono fun _ h => h.2) ht⟩

end UniqueCFT.Selection.AngularProbe
end
