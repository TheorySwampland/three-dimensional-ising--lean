module

public import IsingI.Comparison
import IsingI.Compose
import IsingI.Dilation
import NonzeroQFT.HermiteCompactness
import NonzeroQFT.Magnetization
import Mathlib.Topology.Algebra.InfiniteSum.ContinuousEval
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Recover a prescribed subsequential field law at reciprocal integer meshes.
Rounding changes the sampling locations by a dilation tending to the identity.
The variance correction is controlled in L², and a tight metric realization
makes this change negligible against every bounded continuous observable. -/

@[expose] public section
noncomputable section
namespace IsingI

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (inverseScale isMesh_inverseScale
  isMagnetizationAtMesh cutoffRealizationOfHermiteCovariance
  CutoffRealization continuous_rawMagnetization)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (exists_normalizedMagnetization_L2_seminorm exists_probeFieldLaw_secondMoment_seminorm)

/-- The square root in the variance normalization is the L² norm. -/
private theorem lpNorm_raw (ν : CriticalState) {a : ℝ} (ha : 0 < a) :
    lpNorm (fun σ => rawMagnetization a σ selectionTest.test) 2 ν.val.toMeasure =
      normalization ν selectionTest a := by
  have hc : Continuous (fun σ => rawMagnetization a σ selectionTest.test) :=
    (continuous_eval_const _).comp (continuous_rawMagnetization ha)
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hc.measurable.aestronglyMeasurable, normalization, Real.sqrt_eq_rpow]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs, one_div]

private theorem lpNorm_selection (ν : CriticalState) {a : ℝ} (ha : 0 < a) :
    lpNorm (fun σ => normalizedMagnetization ν selectionTest a σ selectionTest.test)
      2 ν.val.toMeasure = 1 := by
  have hp := selectionTest_normalization_pos ν ha
  change lpNorm ((normalization ν selectionTest a)⁻¹ •
    (fun σ => rawMagnetization a σ selectionTest.test)) 2 ν.val.toMeasure = 1
  rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg (inv_pos.mpr hp).le,
    lpNorm_raw ν ha, inv_mul_cancel₀ hp.ne']

/-- Dilating sampling points and multiplying by the volume Jacobian
changes the raw field at mesh b to the one at mesh r b. -/
private theorem raw_dilate {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (σ : SpinConfiguration) (f : RealTest) :
    rawMagnetization (r * b) σ f = r ^ 3 * rawMagnetization b σ (dilateTest r hr f) := by
  have ha : IsMagnetizationAtMesh (r * b) := isMagnetizationAtMesh (mul_pos hr hb)
  have hb' : IsMagnetizationAtMesh b := isMagnetizationAtMesh hb
  refine (hasSum_apply (ha.1 σ) f).unique
    (((hasSum_apply (hb'.1 σ) (dilateTest r hr f)).mul_left (r ^ 3)).congr_fun ?_)
  intro x
  change ((r * b) ^ 3 * spinValue σ x) * f (latticePoint (r * b) x) =
    r ^ 3 * ((b ^ 3 * spinValue σ x) * f (r • latticePoint b x))
  have h : latticePoint (r * b) x = r • latticePoint b x := by
    ext i
    simp only [latticePoint, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [h, mul_pow]
  ring

/-- Standard deviation of the changed normalization test in the old units. -/
private def meshNorm (ν : CriticalState) (b : ℝ) (f : RealTest) : ℝ :=
  lpNorm (fun σ => normalizedMagnetization ν selectionTest b σ f) 2 ν.val.toMeasure

private theorem field_dilate (ν : CriticalState) {b r : ℝ} (hb : 0 < b) (hr : 0 < r)
    (σ : SpinConfiguration) :
    normalizedMagnetization ν selectionTest (r * b) σ =
      (meshNorm ν b (dilateTest r hr selectionTest.test))⁻¹ •
        (normalizedMagnetization ν selectionTest b σ).comp (dilateTest r hr) := by
  let c := (normalization ν selectionTest b)⁻¹ * (r ^ 3)⁻¹
  have hc : 0 < c := mul_pos (inv_pos.mpr (selectionTest_normalization_pos ν hb))
    (inv_pos.mpr (pow_pos hr _))
  have heq (τ : SpinConfiguration) (f : RealTest) :
      normalizedMagnetization ν selectionTest b τ (dilateTest r hr f) =
        c * rawMagnetization (r * b) τ f := by
    rw [raw_dilate hb hr, normalizedMagnetization, smul_apply, smul_eq_mul]
    dsimp only [c]
    rw [mul_assoc, ← mul_assoc (r ^ 3)⁻¹, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  have hn : meshNorm ν b (dilateTest r hr selectionTest.test) =
      c * normalization ν selectionTest (r * b) := by
    unfold meshNorm
    simp_rw [heq]
    change lpNorm (c • (fun τ => rawMagnetization (r * b) τ selectionTest.test)) 2
      ν.val.toMeasure = _
    rw [lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg hc.le, lpNorm_raw ν (mul_pos hr hb)]
  ext f
  rw [hn, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, heq, mul_inv_rev,
    mul_assoc, ← mul_assoc c⁻¹, inv_mul_cancel₀ hc.ne', one_mul]
  rfl

private theorem law_dilate (ν : CriticalState) {b r : ℝ} (hb : 0 < b) (hr : 0 < r) :
    normalizedFieldLaw ν selectionTest (r * b) =
      (normalizedFieldLaw ν selectionTest b).map (fun ω : TemperedField =>
        (meshNorm ν b (dilateTest r hr selectionTest.test))⁻¹ • ω.comp (dilateTest r hr)) := by
  have hc : Continuous (normalizedMagnetization ν selectionTest b) :=
    (continuous_const_smul _).comp (continuous_rawMagnetization hb)
  have hd : Continuous (fun ω : TemperedField =>
      (meshNorm ν b (dilateTest r hr selectionTest.test))⁻¹ • ω.comp (dilateTest r hr)) :=
    (continuous_const_smul _).comp (continuous_comp_right _)
  apply ProbabilityMeasure.toMeasure_injective
  simp only [normalizedFieldLaw, ProbabilityMeasure.toMeasure_map,
    Measure.map_map hd.measurable hc.measurable]
  exact congrArg (fun F => Measure.map F ν.val.toMeasure) (funext (field_dilate ν hb hr))

/-- Uniform covariance control at reciprocal spacings makes the changed
standard deviation converge to one whenever the tests converge. -/
private theorem tendsto_meshNorm (ν : CriticalState) {N : ℕ → ℕ} (hN : ∀ j, 0 < N j)
    {f : ℕ → RealTest} (hf : Tendsto f atTop (𝓝 selectionTest.test)) :
    Tendsto (fun j => meshNorm ν (inverseScale N j) (f j)) atTop (𝓝 1) := by
  obtain ⟨q, hq, hb⟩ := exists_normalizedMagnetization_L2_seminorm ν
  have hlim : Tendsto (fun j => q (f j - selectionTest.test)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      (hq.tendsto _).comp (hf.sub_const selectionTest.test)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun j => ?_) hlim
  let b := inverseScale N j
  have hpos : 0 < b := inv_pos.mpr (Nat.cast_pos.mpr (hN j))
  let X (g : RealTest) := fun σ => normalizedMagnetization ν selectionTest b σ g
  have hX (g : RealTest) : MemLp (X g) 2 ν.val.toMeasure ∧
      lpNorm (X g) 2 ν.val.toMeasure ≤ q g :=
    hb (N j) (hN j) (isMagnetizationAtMesh hpos) g
  have hone : lpNorm (X selectionTest.test) 2 ν.val.toMeasure = 1 := lpNorm_selection ν hpos
  have hsub : X (f j - selectionTest.test) = X (f j) - X selectionTest.test :=
    funext fun σ => map_sub _ _ _
  have hle := (hX (f j - selectionTest.test)).2
  rw [hsub] at hle
  have hupper := lpNorm_le_lpNorm_add_lpNorm_sub' (f := X (f j))
    (hX selectionTest.test).1 (by norm_num)
  have hlower := lpNorm_le_lpNorm_add_lpNorm_sub (f := X selectionTest.test)
    (hX (f j)).1 (by norm_num)
  change ‖lpNorm (X (f j)) 2 ν.val.toMeasure - 1‖ ≤ _
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith only [hle, hupper, hlower, hone]

/-- On the metric carrier, convergence along every convergent sequence of
arguments gives uniform convergence on each compact set. -/
private theorem eventually_small_compact {X : Type} [TopologicalSpace X]
    [FirstCountableTopology X] (F : ℕ → X → ℝ)
    (hF : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → X) (u : X),
      Tendsto x atTop (𝓝 u) → Tendsto (fun i => F (k i) (x i)) atTop (𝓝 0))
    {K : Set X} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ x ∈ K, ‖F j x‖ ≤ ε := by
  by_contra h
  obtain ⟨k, hk, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.mp h)
  push Not at hbad
  choose x hx hlarge using hbad
  obtain ⟨u, _, s, hs, hu⟩ := hK.tendsto_subseq hx
  have ht := (hF (k ∘ s) (hk.comp hs.tendsto_atTop) (x ∘ s) u hu).norm
  rw [norm_zero] at ht
  obtain ⟨i, hi⟩ := (ht.eventually (eventually_lt_nhds hε)).exists
  exact (hlarge (s i)).not_ge hi.le

/-- Tightness controls the contribution off the compact set, uniformly in
the index of the varying law. -/
private theorem tendsto_integral_realization {P : ℕ → FieldLaw}
    (R : CutoffRealization P) (F : ℕ → R.Carrier → ℝ)
    (hc : ∀ j, Continuous (F j)) {B : ℝ} (hB : 0 < B) (hb : ∀ j x, ‖F j x‖ ≤ B)
    (hF : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop → ∀ (x : ℕ → R.Carrier) (u : R.Carrier),
      Tendsto x atTop (𝓝 u) → Tendsto (fun i => F (k i) (x i)) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x, F j x ∂(R.cutoff j).toMeasure) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall
    (fun j => ha.trans_le (norm_nonneg _)), fun ε hε => ?_⟩
  have he : 0 < ε / 3 := by positivity
  have hd := div_pos he hB
  obtain ⟨K, hK, htail⟩ :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp R.isTight
      (ENNReal.ofReal (ε / 3 / B)) (ENNReal.ofReal_pos.mpr hd)
  filter_upwards [eventually_small_compact F hF hK he] with j hj
  let ρ := (R.cutoff j).toMeasure
  have hint : Integrable (F j) ρ := (integrable_const B).mono'
    (hc j).measurable.aestronglyMeasurable (Eventually.of_forall (hb j))
  have hm : ρ.real Kᶜ ≤ ε / 3 / B := by
    have h := htail ρ ⟨R.cutoff j, Set.mem_range_self j, rfl⟩
    simpa only [Measure.real, ENNReal.toReal_ofReal hd.le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [← integral_add_compl hK.measurableSet hint]
  apply lt_of_le_of_lt (norm_add_le _ _)
  have hi := (norm_setIntegral_le_of_norm_le_const (measure_lt_top ρ K) hj).trans
    (mul_le_of_le_one_right he.le measureReal_le_one)
  have ho := (norm_setIntegral_le_of_norm_le_const (f := F j) (measure_lt_top ρ Kᶜ)
    (fun x _ => hb j x)).trans ((le_div_iff₀' hB).mp hm)
  exact (add_le_add hi ho).trans_lt (by linarith only [hε])

/-- Recover convergence of a tight sequence from convergence of its images
under transformations tending sequentially to the identity. This argument
does not require the strong dual itself to be metrizable. -/
private theorem tendsto_of_map_realization {P : ℕ → FieldLaw} {μ : FieldLaw}
    (R : CutoffRealization P) (T : ℕ → TemperedField → TemperedField)
    (hc : ∀ j, Continuous (T j))
    (hT : ∀ (k : ℕ → ℕ), Tendsto k atTop atTop →
      ∀ (u : ℕ → TemperedField) (ω : TemperedField), Tendsto u atTop (𝓝 ω) →
        Tendsto (fun i => T (k i) (u i)) atTop (𝓝 ω))
    (ht : Tendsto (fun j => (P j).map (T j)) atTop (𝓝 μ)) :
    Tendsto P atTop (𝓝 μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro G
  let F (j : ℕ) (x : R.Carrier) := G (R.realize x) - G (T j (R.realize x))
  have hF : ∀ j, Continuous (F j) := fun j =>
    (G.continuous.comp R.realize.continuous).sub
      (G.continuous.comp ((hc j).comp R.realize.continuous))
  have hB : 0 < ‖G‖ + ‖G‖ + 1 := by positivity
  have hb (j : ℕ) (x : R.Carrier) : ‖F j x‖ ≤ ‖G‖ + ‖G‖ + 1 :=
    (norm_sub_le _ _).trans ((add_le_add (G.norm_coe_le_norm _) (G.norm_coe_le_norm _)).trans
      (le_add_of_nonneg_right zero_le_one))
  have hlim : Tendsto (fun j => ∫ x, F j x ∂(R.cutoff j).toMeasure) atTop (𝓝 0) := by
    apply tendsto_integral_realization R F hF hB hb
    intro k hk x u hx
    have hs := (R.realize.continuous.tendsto u).comp hx
    have hg := G.continuous.tendsto (R.realize u)
    simpa only [Function.comp_def, F, sub_self] using
      (hg.comp hs).sub (hg.comp (hT k hk _ _ hs))
  have h := hlim.add (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht G)
  rw [zero_add] at h
  refine h.congr fun j => ?_
  let ρ := (R.cutoff j).toMeasure
  have hi (A : R.Carrier → TemperedField) (hA : Continuous A) :
      Integrable (fun x => G (A x)) ρ :=
    (integrable_const ‖G‖).mono' (G.continuous.comp hA).measurable.aestronglyMeasurable
      (Eventually.of_forall fun _ => G.norm_coe_le_norm _)
  have hlaw : P j = (R.cutoff j).map R.realize := (R.law_eq j).symm
  have hR := R.realize.continuous
  have hRT := (hc j).comp hR
  rw [hlaw]
  simp only [ProbabilityMeasure.toMeasure_map, Measure.map_map (hc j).measurable hR.measurable]
  rw [integral_map hRT.measurable.aemeasurable G.continuous.measurable.aestronglyMeasurable,
    integral_map hR.measurable.aemeasurable G.continuous.measurable.aestronglyMeasurable]
  exact eq_sub_iff_add_eq.mp (integral_sub (hi _ hR) (hi _ hRT))

/-- Integer-mesh laws have a common tight realization by the Hermite
covariance estimate. No monotonicity of the radii is needed here. -/
private theorem inverse_realization (ν : CriticalState) {N : ℕ → ℕ}
    (hN : ∀ j, 0 < N j) :
    Nonempty (CutoffRealization (normalizedFieldLaw ν selectionTest ∘ inverseScale N)) := by
  obtain ⟨q, hq, hb⟩ := exists_probeFieldLaw_secondMoment_seminorm ν
  have hpos (j : ℕ) : 0 < inverseScale N j := inv_pos.mpr (Nat.cast_pos.mpr (hN j))
  have h (j : ℕ) := hb (N j) (hN j) (isMagnetizationAtMesh (hpos j))
  apply cutoffRealizationOfHermiteCovariance _ q hq 1 zero_le_one (fun j f => (h j f).1)
  intro j f
  rw [one_mul]
  exact (h j f).2

/-- Replacing rⱼ/Nⱼ by 1/Nⱼ preserves the given weak limit whenever
rⱼ ≥ 1 and rⱼ → 1. -/
private theorem inverse_of_dilated {ν : CriticalState} {μ : FieldLaw}
    {N : ℕ → ℕ} (hN : ∀ j, 0 < N j) {r : ℕ → ℝ}
    (hle : ∀ j, 1 ≤ r j) (hr : Tendsto r atTop (𝓝 1))
    (ht : Tendsto (fun j => normalizedFieldLaw ν selectionTest (r j * inverseScale N j))
      atTop (𝓝 μ)) :
    Tendsto (normalizedFieldLaw ν selectionTest ∘ inverseScale N) atTop (𝓝 μ) := by
  have hrp (j : ℕ) : 0 < r j := zero_lt_one.trans_le (hle j)
  let L (j : ℕ) := dilateTest (r j) (hrp j)
  let c (j : ℕ) := (meshNorm ν (inverseScale N j) (L j selectionTest.test))⁻¹
  let T (j : ℕ) (ω : TemperedField) := c j • ω.comp (L j)
  have hL : Tendsto L atTop (𝓝 (ContinuousLinearMap.id ℝ RealTest)) :=
    tendsto_dilateTest hrp hle hr
  have hf : Tendsto (fun j => L j selectionTest.test) atTop (𝓝 selectionTest.test) :=
    ((continuous_eval_const selectionTest.test).tendsto _).comp hL
  have hc : Tendsto c atTop (𝓝 1) := by
    simpa only [inv_one, c] using (tendsto_meshNorm ν hN hf).inv₀ one_ne_zero
  apply tendsto_of_map_realization (inverse_realization ν hN).some T
  · exact fun j => (continuous_const_smul _).comp (continuous_comp_right _)
  · intro k hk u ω hu
    simpa only [T, Function.comp_def, one_smul] using
      (hc.comp hk).smul (tendsto_comp_field hu (hL.comp hk))
  · refine ht.congr fun j => ?_
    exact law_dilate ν (inv_pos.mpr (Nat.cast_pos.mpr (hN j))) (hrp j)

/-- Rounding each reciprocal spacing up to the next integer already
preserves weak convergence along the entire original index sequence. -/
theorem selection_tendsto_rounded {ν : CriticalState} {a : ℕ → ℝ} {μ : FieldLaw}
    (ht : IsSubsequentialScalingLimit ν selectionTest a μ) :
    Tendsto (normalizedFieldLaw ν selectionTest ∘ inverseScale (fun j => ⌈(a j)⁻¹⌉₊))
      atTop (𝓝 μ) := by
  let N (j : ℕ) := ⌈(a j)⁻¹⌉₊
  let r (j : ℕ) := a j * (N j : ℝ)
  have ha := ht.1.1
  have hN (j : ℕ) : 0 < N j := Nat.ceil_pos.mpr (inv_pos.mpr (ha j))
  have hlo (j : ℕ) : 1 ≤ r j :=
    (mul_inv_cancel₀ (ha j).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (ha j).le)
  have hhi (j : ℕ) : r j ≤ 1 + a j := by
    have h := mul_lt_mul_of_pos_left
      (Nat.ceil_lt_add_one (inv_pos.mpr (ha j)).le) (ha j)
    rw [mul_add, mul_inv_cancel₀ (ha j).ne', mul_one] at h
    exact h.le
  have hr : Tendsto r atTop (𝓝 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using ht.1.2.const_add 1) hlo hhi
  apply inverse_of_dilated hN hlo hr
  refine ht.2.congr fun j => ?_
  simp only [Function.comp_apply, r, inverseScale, mul_assoc,
    mul_inv_cancel₀ (Nat.cast_pos.mpr (hN j) : 0 < (N j : ℝ)).ne', mul_one]

/-- Every selection-test limit at arbitrary vanishing positive mesh occurs
at reciprocal integer spacings with strictly increasing radii. -/
theorem selection_real_to_inverse {ν : CriticalState} {a : ℕ → ℝ} {μ : FieldLaw}
    (ht : IsSubsequentialScalingLimit ν selectionTest a μ) :
    ∃ N : ℕ → ℕ, StrictMono N ∧ (∀ j, 0 < N j) ∧
      IsSubsequentialScalingLimit ν selectionTest (inverseScale N) μ := by
  let N (j : ℕ) := ⌈(a j)⁻¹⌉₊
  have hN (j : ℕ) : 0 < N j := Nat.ceil_pos.mpr (inv_pos.mpr (ht.1.1 j))
  have ha : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, Eventually.of_forall ht.1.1⟩
  have hs : Tendsto N atTop atTop :=
    tendsto_nat_ceil_atTop.comp (tendsto_inv_nhdsGT_zero.comp ha)
  obtain ⟨k, hk, hm⟩ := strictMono_subseq_of_tendsto_atTop hs
  have hp (j : ℕ) : 0 < (N ∘ k) j := hN (k j)
  exact ⟨N ∘ k, hm, hp, isMesh_inverseScale hm hp,
    (selection_tendsto_rounded ht).comp hk.tendsto_atTop⟩

end IsingI
end
