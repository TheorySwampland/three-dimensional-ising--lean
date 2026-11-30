module

public import NonzeroQFT.JointMeasureDensity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! Almost-everywhere angular symmetry of the measurable separated joint densities. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory Filter Function Set
open scoped Topology

theorem HasMeasurableSeparatedDensity.locallyIntegrableOn {M : MomentDistribution}
    {K : CorrelationKernel} (h : HasMeasurableSeparatedDensity M K) (n : ℕ) :
    LocallyIntegrableOn (K n) {x | Injective x} volume := by
  intro x hx
  have hy : x ∈ {y : Config 2 n | Injective y} := hx
  rw [injective_iUnion_separatedConfigRegion] at hy
  obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
  let U := separatedConfigRegion n (k + 1) (1 / (k + 1 : ℝ))
  obtain ⟨C, hC⟩ := (h n).2.2.1 (k + 1) (1 / (k + 1 : ℝ)) (by positivity)
  have hfinite : (volume : Measure (Config 2 n)) U < ⊤ := by
    apply (measure_mono (t := Metric.ball 0 ((k + 1 : ℕ) : ℝ)) ?_).trans_lt measure_ball_lt_top
    exact fun y hy => by simpa only [Metric.mem_ball, dist_zero_right] using hy.1
  refine ⟨U, nhdsWithin_le_nhds ((isOpen_separatedConfigRegion ..).mem_nhds hk), ?_⟩
  exact (integrableOn_const (C := (C : ℝ)) hfinite.ne).mono'
    (h n).1.aestronglyMeasurable (hC.mono fun y hy => by
      simpa only [Real.norm_of_nonneg ((h n).2.1 y)] using hy)

/-- The density of the rotated distribution is its pullback by the inverse rotation. -/
theorem HasMeasurableSeparatedDensity.rotated_integral {M : MomentDistribution}
    {K : CorrelationKernel} (h : HasMeasurableSeparatedDensity M K) (n : ℕ)
    (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (f : Test 2 n) (hf : HasCompactSupport (f : Config 2 n → ℂ))
    (hs : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    Integrable (fun x => (K n ((rotationConfigEquiv Q hQ).symm x) : ℂ) * f x) volume ∧
      M n (rotationTestCLM Q hQ f) =
        ∫ x, (K n ((rotationConfigEquiv Q hQ).symm x) : ℂ) * f x := by
  let R := rotationConfigEquiv (n := n) Q hQ
  have hR : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_rotationConfigEquiv Q hQ
  obtain ⟨hcR, hsR⟩ := rotationTestCLM_compact_separated Q hQ hf hs
  obtain ⟨hi, hM⟩ := (h n).2.2.2 (rotationTestCLM Q hQ f) hcR hsR
  have hi' : Integrable (fun x => (K n x : ℂ) * f (R x)) volume := hi
  refine ⟨?_, hM.trans ?_⟩
  · change Integrable (fun x => (K n (R.symm x) : ℂ) * f x) volume
    simpa only [Function.comp_def, Homeomorph.toMeasurableEquiv_symm_coe,
      ContinuousLinearEquiv.coe_symm_toHomeomorph, R.apply_symm_apply] using
      hR.symm.integrable_comp_of_integrable hi'
  · change (∫ x, (K n x : ℂ) * f (R x)) = _
    simpa only [Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
      R.symm_apply_apply] using hR.integral_comp' (fun x => (K n (R.symm x) : ℂ) * f x)

/-- Invariance on compact separated tests forces a measurable joint density
to be invariant almost everywhere under each fixed orthogonal transformation. -/
theorem HasMeasurableSeparatedDensity.ae_rotation_invariant
    {M : MomentDistribution} {K : CorrelationKernel} (h : HasMeasurableSeparatedDensity M K)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hM : ∀ f : Test 2 n, HasCompactSupport (f : Config 2 n → ℂ) →
      Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) →
      M n (rotationTestCLM Q hQ f) = M n f) :
    ∀ᵐ x ∂(volume : Measure (Config 2 n)), K n (rotationConfigEquiv Q hQ x) = K n x := by
  let R := rotationConfigEquiv (n := n) Q hQ
  let S : Set (Config 2 n) := {x | Injective x}
  have hopen : IsOpen S := isOpen_setOf_injective_config 2 n
  have hR : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_rotationConfigEquiv Q hQ
  have hloc := h.locallyIntegrableOn n
  have hlocR : LocallyIntegrableOn (K n ∘ R.symm) S volume := by
    intro x hx
    have hy : R.symm x ∈ S := (rotationPointEquiv Q hQ).symm.injective.comp hx
    obtain ⟨U, hU, hint⟩ := hloc (R.symm x) hy
    change U ∈ 𝓝[S] R.symm x at hU
    rw [hopen.nhdsWithin_eq hy] at hU
    exact ⟨R.symm ⁻¹' U, nhdsWithin_le_nhds (R.symm.continuous.continuousAt hU),
      (hR.symm.integrableOn_comp_preimage R.toHomeomorph.toMeasurableEquiv.symm.measurableEmbedding).2 hint⟩
  have hae : ∀ᵐ y ∂(volume : Measure (Config 2 n)), y ∈ S → ((K n ∘ R.symm) - K n) y = 0 := by
    apply hopen.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hlocR.sub hloc)
    intro g hdiff hsupp hsub
    let f : Test 2 n := SchwartzMap.postcompCLM Complex.ofRealCLM (hsupp.toSchwartzMap hdiff)
    have hf (y : Config 2 n) : f y = (g y : ℂ) := rfl
    have hfs : tsupport (f : Config 2 n → ℂ) ⊆ tsupport g :=
      tsupport_comp_subset (g := fun y : ℝ => (y : ℂ)) Complex.ofReal_zero g
    have hfcomp : HasCompactSupport (f : Config 2 n → ℂ) :=
      HasCompactSupport.of_support_subset_isCompact hsupp ((subset_tsupport _).trans hfs)
    have hfsep : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n) :=
      Set.disjoint_left.mpr fun y hy ⟨i, j, hij, heq⟩ => hij (hsub (hfs hy) heq)
    obtain ⟨hi, hI⟩ := (h n).2.2.2 f hfcomp hfsep
    obtain ⟨hiR, hIR⟩ := h.rotated_integral n Q hQ f hfcomp hfsep
    have heq : (∫ y, (K n (R.symm y) : ℂ) * f y) = ∫ y, (K n y : ℂ) * f y :=
      hIR.symm.trans ((hM f hfcomp hfsep).trans hI)
    have hreal : (∫ y, g y * K n (R.symm y)) = ∫ y, g y * K n y := by
      apply Complex.ofReal_injective
      simpa only [hf, ← Complex.ofReal_mul, integral_complex_ofReal, mul_comm] using heq
    have hxi : Integrable (fun y => g y * K n y) volume := by
      simpa only [hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hi.re
    have hxiR : Integrable (fun y => g y * K n (R.symm y)) volume := by
      simpa only [R, hf, ← Complex.ofReal_mul, RCLike.re_eq_complex_re,
        Complex.ofReal_re, mul_comm] using hiR.re
    simp only [Pi.sub_apply, Function.comp_apply, smul_eq_mul, mul_sub]
    rw [integral_sub hxiR hxi, hreal, sub_self]
  have hinv : ∀ᵐ y ∂(volume : Measure (Config 2 n)), K n (R.symm y) = K n y := by
    filter_upwards [hae, ae_injective_config n] with y he hy using sub_eq_zero.mp (he hy)
  filter_upwards [hR.quasiMeasurePreserving.tendsto_ae.eventually hinv] with x hx
  change K n (R.symm (R x)) = K n (R x) at hx
  simpa only [R.symm_apply_apply] using hx.symm

/-- Almost-everywhere invariance for a fixed rotation suffices for equality of
the rotated and original distributions on every compact separated test. -/
theorem HasMeasurableSeparatedDensity.rotation_invariant_of_ae
    {M : MomentDistribution} {K : CorrelationKernel} (h : HasMeasurableSeparatedDensity M K)
    (n : ℕ) (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1)
    (hK : ∀ᵐ x ∂(volume : Measure (Config 2 n)), K n (rotationConfigEquiv Q hQ x) = K n x)
    (f : Test 2 n) (hf : HasCompactSupport (f : Config 2 n → ℂ))
    (hs : Disjoint (tsupport (f : Config 2 n → ℂ)) (coincidenceLocus 2 n)) :
    M n (rotationTestCLM Q hQ f) = M n f := by
  let R := rotationConfigEquiv (n := n) Q hQ
  have hR : MeasurePreserving R.toHomeomorph.toMeasurableEquiv volume volume :=
    measurePreserving_rotationConfigEquiv Q hQ
  rw [(h.rotated_integral n Q hQ f hf hs).2, ((h n).2.2.2 f hf hs).2]
  apply integral_congr_ae
  filter_upwards [hR.symm.quasiMeasurePreserving.tendsto_ae.eventually hK] with x hx
  change K n (R (R.symm x)) = K n (R.symm x) at hx
  rw [R.apply_symm_apply] at hx
  exact congrArg (fun t : ℝ => (t : ℂ) * f x) hx.symm

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
