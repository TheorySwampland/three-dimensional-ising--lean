module

public import ConstructiveQFT.Model.Ising3D.Definition
public import NonzeroQFT.OSClusterProduct
public import PositiveFourth.Common
public import QFTInfra.OsterwalderSchraderAxiom.ScalarField
import NonzeroQFT.OSReality
import SchwartzNuclear.HermiteTensorProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Clustering for joint Schwartz tests

The Hermite expansion yields density of finite linear combinations of real
product tests. On this span the field law gives a Cauchy–Schwarz estimate.
Continuity extends the estimate to joint tests, and translation invariance
keeps the two quadratic factors fixed. Equicontinuity then extends the
polynomial cluster limit to both blocks simultaneously.
-/

@[expose] public section
noncomputable section
namespace IsingI

open ConstructiveQFT.Model.Ising3D.ScalingLimit ConstructiveQFT.OsterwalderSchraderAxiom
open Filter MeasureTheory
open scoped Topology

private def tensorSpan (n : ℕ) : Submodule ℂ (Test 2 n) :=
  Submodule.span ℂ {t : Test 2 n | ∃ f : Fin n → RealTest, IsRealTensor f t}

section Hermite

open GaussianField

private def flatten {n d : ℕ} (e : Fin n × Fin 3 ≃ Fin d) :
    Config 2 n ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (((LinearEquiv.curry ℝ ℝ (Fin n) (Fin 3)).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm)).toContinuousLinearEquiv).trans
      (EuclideanSpace.equiv (Fin d) ℝ).symm

private theorem flatten_apply {n d : ℕ} (e : Fin n × Fin 3 ≃ Fin d)
    (x : Config 2 n) (i : Fin n) (j : Fin 3) :
    flatten e x (e (i,j)) = x i j := by
  change x (e.symm (e (i,j))).1 (e.symm (e (i,j))).2 = _
  rw [e.symm_apply_apply]

private def complexify (n : ℕ) : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n :=
  SchwartzMap.postcompCLM Complex.ofRealCLM

/-- The joint Hermite basis splits into one three-dimensional real factor per insertion. -/
private theorem hermite_mem {n d : ℕ} (e : Fin n × Fin 3 ≃ Fin d) (α : MultiIndex d) :
    complexify n (schwartzDomCongr (flatten e) (schwartzHermiteBasisNd d α)) ∈
      tensorSpan n := by
  let f : Fin n → RealTest := fun i =>
    schwartzDomCongr (EuclideanSpace.equiv (Fin 3) ℝ).symm
      (schwartzHermiteBasisNd 3 (fun j => α (e (i,j))))
  refine Submodule.subset_span ⟨f, fun x => ?_⟩
  change ((∏ k, hermiteFunction (α k) (flatten e x k) : ℝ) : ℂ) =
    ((∏ i, ∏ j, hermiteFunction (α (e (i,j))) (x i j) : ℝ) : ℂ)
  rw [← e.prod_comp (fun k => hermiteFunction (α k) (flatten e x k)),
    Fintype.prod_prod_type]
  simp only [flatten_apply]

private theorem complexify_mem {n : ℕ} (f : SchwartzMap (Config 2 n) ℝ) :
    complexify n f ∈ (tensorSpan n).topologicalClosure := by
  cases n with
  | zero =>
    let u : SchwartzMap (Config 2 0) ℝ := (HasCompactSupport.of_compactSpace
      (fun _ : Config 2 0 => (1 : ℝ))).toSchwartzMap contDiff_const
    have hu : complexify 0 u ∈ tensorSpan 0 := by
      refine Submodule.subset_span ⟨Fin.elim0, fun x => ?_⟩
      change ((1 : ℝ) : ℂ) = _
      simp
    have heq : complexify 0 f = (f 0 : ℂ) • complexify 0 u := by
      ext x
      change (f x : ℂ) = (f 0 : ℂ) * ((1 : ℝ) : ℂ)
      rw [Subsingleton.elim x 0, Complex.ofReal_one, mul_one]
    rw [heq]
    exact (tensorSpan 0).le_topologicalClosure ((tensorSpan 0).smul_mem _ hu)
  | succ n =>
    let e : Fin (n+1) × Fin 3 ≃ Fin (3*n+2+1) := Fintype.equivFinOfCardEq (by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; omega)
    let L : SchwartzMap (EuclideanSpace ℝ (Fin (3*n+2+1))) ℝ ≃L[ℝ]
        SchwartzMap (Config 2 (n+1)) ℝ := schwartzDomCongr (flatten e)
    obtain ⟨g, rfl⟩ := L.surjective f
    have h := ((schwartz_hermite_completeness_nd (3*n+2) g).mapL L.toContinuousLinearMap).mapL
      (complexify (n+1))
    apply (tensorSpan (n+1)).isClosed_topologicalClosure.mem_of_tendsto h
    apply Eventually.of_forall
    intro s
    apply (tensorSpan (n+1)).le_topologicalClosure
    apply Submodule.sum_mem
    intro k _
    rw [map_smul, map_smul]
    exact (tensorSpan (n+1)).smul_of_tower_mem _ (hermite_mem e _)

/-- Density in the full joint Schwartz topology, including arity zero. -/
theorem schwartzTensorDensity : SchwartzTensorDensity := by
  intro n F
  change F ∈ (tensorSpan n).topologicalClosure
  let u := F.postcompCLM Complex.reCLM
  let v := F.postcompCLM Complex.imCLM
  have heq : F = complexify n u + Complex.I • complexify n v := by
    ext x
    change F x = ((F x).re : ℂ) + Complex.I * ((F x).im : ℂ)
    rw [mul_comm Complex.I, Complex.re_add_im]
  rw [heq]
  exact add_mem (complexify_mem u) ((tensorSpan n).topologicalClosure.smul_mem _ (complexify_mem v))

end Hermite

section Tensor

open scoped ContDiff
open SchwartzMap

variable {D E F : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private theorem norm_iteratedFDeriv_comp_le_of_norm_le_one
    (f : SchwartzMap E ℂ) (L : D →L[ℝ] E) (hL : ‖L‖ ≤ 1) (n : ℕ) (x : D) :
    ‖iteratedFDeriv ℝ n (f ∘ L) x‖ ≤ ‖iteratedFDeriv ℝ n f (L x)‖ := by
  rw [L.iteratedFDeriv_comp_right (f.smooth ⊤) x (mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hL)


private def testBound (k n : ℕ) (f : SchwartzMap E ℂ) : ℝ :=
  2 ^ k * (Finset.Iic (k, n)).sup (fun m => SchwartzMap.seminorm ℝ m.1 m.2) f

private theorem continuous_testBound (k n : ℕ) :
    Continuous (testBound (E := E) k n) :=
  ((schwartz_withSeminorms ℝ E ℂ).continuous_finsetSup_seminorm
    (Finset.Iic (k, n))).const_mul _

private def productBound (k n : ℕ) (f : SchwartzMap E ℂ) (g : SchwartzMap F ℂ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (testBound k n f * testBound k n g)

/-- The Leibniz estimate in `NonzeroQFT.OSTensor`, retaining the two seminorms. -/
private theorem external_bound (k n : ℕ) (f : SchwartzMap E ℂ) (g : SchwartzMap F ℂ) :
    SchwartzMap.seminorm ℝ k n (f.externalProduct g) ≤ productBound k n f g := by
  let Cf := testBound k n f
  let Cg := testBound k n g
  apply SchwartzMap.seminorm_le_bound
  · unfold productBound testBound
    positivity
  intro x
  change ‖x‖ ^ k * ‖iteratedFDeriv ℝ n (fun y : E × F => f y.1 * g y.2) x‖ ≤
    ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * (Cf * Cg)
  have hf : ContDiff ℝ ∞ (fun y : E × F => f y.1) := f.smooth'.comp contDiff_fst
  have hg : ContDiff ℝ ∞ (fun y : E × F => g y.2) := g.smooth'.comp contDiff_snd
  have hw : ‖x‖ ^ k ≤ (1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k := by
    rw [← mul_pow, Prod.norm_def]
    apply pow_le_pow_left₀ (by positivity)
    rw [max_le_iff]
    have h := mul_nonneg (norm_nonneg x.1) (norm_nonneg x.2)
    constructor <;> nlinarith [norm_nonneg x.1, norm_nonneg x.2]
  refine (mul_le_mul_of_nonneg_left (norm_iteratedFDeriv_mul_le hf hg x (by simp)) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hif : i ≤ n := Finset.mem_range_succ_iff.mp hi
  have hf' : ‖iteratedFDeriv ℝ i (fun y : E × F => f y.1) x‖ ≤
      ‖iteratedFDeriv ℝ i f x.1‖ :=
    norm_iteratedFDeriv_comp_le_of_norm_le_one f _ (ContinuousLinearMap.norm_fst_le ℝ E F) _ _
  have hg' : ‖iteratedFDeriv ℝ (n - i) (fun y : E × F => g y.2) x‖ ≤
      ‖iteratedFDeriv ℝ (n - i) g x.2‖ :=
    norm_iteratedFDeriv_comp_le_of_norm_le_one g _ (ContinuousLinearMap.norm_snd_le ℝ E F) _ _
  have hCf : (1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖ ≤ Cf :=
    one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl hif f x.1
  have hCg : (1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖ ≤ Cg :=
    one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (k, n)) le_rfl (Nat.sub_le n i) g x.2
  calc
    _ ≤ ((1 + ‖x.1‖) ^ k * (1 + ‖x.2‖) ^ k) *
        ((n.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x.1‖ *
          ‖iteratedFDeriv ℝ (n - i) g x.2‖) := by gcongr
    _ = (n.choose i : ℝ) * (((1 + ‖x.1‖) ^ k * ‖iteratedFDeriv ℝ i f x.1‖) *
        ((1 + ‖x.2‖) ^ k * ‖iteratedFDeriv ℝ (n - i) g x.2‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul hCf hCg (by positivity) (le_trans (by positivity) hCf)) (by positivity)


private theorem continuous_productBound {X : Type*} [TopologicalSpace X] (k n : ℕ)
    {f : X → SchwartzMap E ℂ} {g : X → SchwartzMap F ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x => productBound k n (f x) (g x)) :=
  continuous_finsetSum _ fun _ _ =>
    (((continuous_testBound k n).comp hf).mul ((continuous_testBound k n).comp hg)).const_mul _

private theorem continuous_externalProduct :
    Continuous (fun x : SchwartzMap E ℂ × SchwartzMap F ℂ => x.1.externalProduct x.2) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, (schwartz_withSeminorms ℝ (E × F) ℂ).tendsto_nhds]
  rintro ⟨k, n⟩ ε hε
  let B (y : SchwartzMap E ℂ × SchwartzMap F ℂ) :=
    productBound k n (y.1 - x.1) y.2 + productBound k n x.1 (y.2 - x.2)
  have hc : Continuous B :=
    (continuous_productBound k n (continuous_fst.sub continuous_const) continuous_snd).add
      (continuous_productBound k n continuous_const (continuous_snd.sub continuous_const))
  have hz : B x = 0 := by simp [B, productBound, testBound]
  filter_upwards [(hc.tendsto x).eventually_lt_const (hz.trans_lt hε)] with y hy
  have heq : y.1.externalProduct y.2 - x.1.externalProduct x.2 =
      (y.1 - x.1).externalProduct y.2 + x.1.externalProduct (y.2 - x.2) := by
    ext z
    simp [sub_mul, mul_sub]
  rw [heq]
  exact ((map_add_le_add _ _ _).trans
    (add_le_add (external_bound k n _ _) (external_bound k n _ _))).trans_lt hy

private theorem continuous_clusterTensor {n m : ℕ} (v : Point 2) :
    Continuous (fun x : Test 2 n × Test 2 m => clusterTensor x.1 x.2 v) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (NonzeroQFT.configSplit 2 n m)).continuous.comp
    (continuous_externalProduct.comp (continuous_fst.prodMk
      ((SchwartzMap.compSubConstCLM ℂ (fun _ : Fin m => v)).continuous.comp continuous_snd)))

end Tensor

section Polynomial

variable {n m : ℕ} {μ : FieldLaw} {M : MomentDistribution}
  {F : Test 2 n} {G : Test 2 m} {A B : TemperedField → ℂ}

/-- A finite operation on real product tests and its evaluation on the field.
The relation keeps a witness, with no uniqueness assumption on tensor expressions. -/
private inductive Evaluates (n : ℕ) : Test 2 n → (TemperedField → ℂ) → Prop
  | pure (f : Fin n → RealTest) (F : Test 2 n) (h : IsRealTensor f F) :
      Evaluates n F (fun ω => ((∏ i, ω (f i) : ℝ) : ℂ))
  | zero : Evaluates n 0 (fun _ => 0)
  | add {F G : Test 2 n} {A B : TemperedField → ℂ} : Evaluates n F A → Evaluates n G B →
      Evaluates n (F + G) (fun ω => A ω + B ω)
  | smul (c : ℂ) {F : Test 2 n} {A : TemperedField → ℂ} : Evaluates n F A →
      Evaluates n (c • F) (fun ω => c * A ω)

private theorem exists_evaluation (h : F ∈ tensorSpan n) :
    ∃ A, Evaluates n F A := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf⟩ := hx
    exact ⟨_, .pure f x hf⟩
  | zero => exact ⟨_, .zero⟩
  | add _ _ _ _ hx hy =>
    obtain ⟨_, hx⟩ := hx
    obtain ⟨_, hy⟩ := hy
    exact ⟨_, hx.add hy⟩
  | smul c _ _ hx =>
    obtain ⟨_, hx⟩ := hx
    exact ⟨_, hx.smul c⟩

private theorem Evaluates.continuous (h : Evaluates n F A) : Continuous A := by
  induction h with
  | pure f _ _ =>
    exact Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun i _ => continuous_eval_const (f i))
  | zero => exact continuous_const
  | add _ _ ha hb => exact ha.add hb
  | smul _ _ ha => exact ha.const_mul _

private theorem Evaluates.conj (h : Evaluates n F A) :
    Evaluates n (conjugateTest n F) (fun ω => starRingEnd ℂ (A ω)) := by
  induction h with
  | pure f t ht =>
    have hreal : conjugateTest n t = t := by ext x; simp [ht x]
    simp only [hreal, Complex.conj_ofReal]
    exact .pure f t ht
  | zero =>
    simp only [map_zero]
    exact .zero
  | add _ _ ha hb =>
    simp only [map_add]
    exact ha.add hb
  | smul c _ ha =>
    have hs (u : Test 2 n) : conjugateTest n (c • u) =
        starRingEnd ℂ c • conjugateTest n u := by ext x; simp
    simp only [hs, map_mul]
    exact ha.smul _

private def IntegralPair (μ : FieldLaw) (M : MomentDistribution)
    (F : Test 2 n) (A : TemperedField → ℂ) (G : Test 2 m) (B : TemperedField → ℂ) : Prop :=
  Integrable (fun ω => A ω * B ω) μ.toMeasure ∧
  M (n + m) (clusterTensor F G 0) = ∫ ω, A ω * B ω ∂μ.toMeasure

private theorem pure_pair (hr : RepresentsFieldMoments μ M)
    {f : Fin n → RealTest} {g : Fin m → RealTest}
    (hf : IsRealTensor f F) (hg : IsRealTensor g G) :
    IntegralPair μ M F (fun ω => ((∏ i, ω (f i) : ℝ) : ℂ))
      G (fun ω => ((∏ j, ω (g j) : ℝ) : ℂ)) := by
  have ht : IsRealTensor (Fin.append f g) (clusterTensor F G 0) := by
    intro x
    rw [clusterTensor_apply, hf, hg, Fin.prod_univ_add, Complex.ofReal_mul]
    simp only [Fin.append_left, Fin.append_right, sub_zero]
  constructor
  · simpa only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, ← Complex.ofReal_mul,
      RCLike.ofReal_eq_complex_ofReal] using (hr (n + m) (Fin.append f g)).1.ofReal (𝕜 := ℂ)
  · rw [hr.apply_realTensor ht]
    simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
      ← Complex.ofReal_mul, integral_complex_ofReal]

private theorem Evaluates.pair (hF : Evaluates n F A) (hG : Evaluates m G B)
    (hr : RepresentsFieldMoments μ M) : IntegralPair μ M F A G B := by
  induction hF with
  | pure f t ht =>
    induction hG with
    | pure g u hu => exact pure_pair hr ht hu
    | zero => simp [IntegralPair]
    | add _ _ h₁ h₂ =>
      unfold IntegralPair at *
      simp only [clusterTensor_add_right, map_add, mul_add, h₁.2, h₂.2,
        integral_add h₁.1 h₂.1]
      exact ⟨h₁.1.add h₂.1, trivial⟩
    | smul c _ h =>
      unfold IntegralPair at *
      simp only [clusterTensor_smul_right, map_smul, smul_eq_mul, mul_left_comm _ c,
        h.2, integral_const_mul]
      exact ⟨h.1.const_mul c, trivial⟩
  | zero => simp [IntegralPair]
  | add _ _ h₁ h₂ =>
    unfold IntegralPair at *
    simp only [clusterTensor_add_left, map_add, add_mul, h₁.2, h₂.2, integral_add h₁.1 h₂.1]
    exact ⟨h₁.1.add h₂.1, trivial⟩
  | smul c _ h =>
    unfold IntegralPair at *
    simp only [clusterTensor_smul_left, map_smul, smul_eq_mul, mul_assoc c,
      h.2, integral_const_mul]
    exact ⟨h.1.const_mul c, trivial⟩

private def blockNorm (M : MomentDistribution) (F : Test 2 n) : ℝ :=
  Real.sqrt (M (n + n) (clusterTensor F (conjugateTest n F) 0)).re

private theorem Evaluates.secondMoment (h : Evaluates n F A)
    (hr : RepresentsFieldMoments μ M) :
    MemLp A 2 μ.toMeasure ∧
    blockNorm M F = Real.sqrt (∫ ω, ‖A ω‖ ^ 2 ∂μ.toMeasure) := by
  obtain ⟨hi, he⟩ := h.pair h.conj hr
  simp only [Complex.mul_conj, Complex.normSq_eq_norm_sq, integral_complex_ofReal] at hi he
  refine ⟨(memLp_two_iff_integrable_sq_norm h.continuous.aestronglyMeasurable).mpr ?_, ?_⟩
  · have hi' : Integrable (fun ω => ((‖A ω‖ ^ 2 : ℝ) : ℂ).re) μ.toMeasure := hi.re
    simpa only [Complex.ofReal_re] using hi'
  · rw [blockNorm, he, Complex.ofReal_re]

private theorem Evaluates.bound (hF : Evaluates n F A) (hG : Evaluates m G B)
    (hr : RepresentsFieldMoments μ M) :
    ‖M (n + m) (clusterTensor F G 0)‖ ≤ blockNorm M F * blockNorm M G := by
  obtain ⟨hA, hFA⟩ := hF.secondMoment hr
  obtain ⟨hB, hGB⟩ := hG.secondMoment hr
  rw [(hF.pair hG hr).2, hFA, hGB]
  apply (norm_integral_le_integral_norm _).trans
  have htwo : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have hc := integral_mul_norm_le_Lp_mul_Lq htwo
    (f := A) (g := B) (μ := μ.toMeasure) (by simpa using hA) (by simpa using hB)
  simpa only [norm_mul, Real.sqrt_eq_rpow, Real.rpow_two] using hc

end Polynomial

section Uniform

variable {μ : FieldLaw} {M : MomentDistribution} {n m : ℕ}

private theorem continuous_blockNorm (M : MomentDistribution) (n : ℕ) :
    Continuous (fun F : Test 2 n => blockNorm M F) :=
  Real.continuous_sqrt.comp (Complex.continuous_re.comp
    ((M (n+n)).continuous.comp ((continuous_clusterTensor 0).comp
      (continuous_id.prodMk (conjugateTest n).continuous))))

private theorem blockNorm_zero (M : MomentDistribution) (n : ℕ) :
    blockNorm M (0 : Test 2 n) = 0 := by simp [blockNorm]

/-- The field Cauchy–Schwarz bound passes to the completed joint test spaces. -/
private theorem pair_bound (hr : RepresentsFieldMoments μ M) (F : Test 2 n) (G : Test 2 m) :
    ‖M (n+m) (clusterTensor F G 0)‖ ≤ blockNorm M F * blockNorm M G := by
  let P (x : Test 2 n × Test 2 m) :=
    ‖M (n+m) (clusterTensor x.1 x.2 0)‖ ≤ blockNorm M x.1 * blockNorm M x.2
  refine ((schwartzTensorDensity n).prod (schwartzTensorDensity m)).induction
    (P := P) ?_ ?_ (F, G)
  · intro x hx
    obtain ⟨_, hF⟩ := exists_evaluation hx.1
    obtain ⟨_, hG⟩ := exists_evaluation hx.2
    exact hF.bound hG hr
  · exact isClosed_le ((M (n+m)).continuous.comp (continuous_clusterTensor 0)).norm
      (((continuous_blockNorm M n).comp continuous_fst).mul
        ((continuous_blockNorm M m).comp continuous_snd))

/-- Simultaneous translation in the doubled block leaves its quadratic form unchanged. -/
private theorem blockNorm_translate (he : IsEuclideanInvariant M) (F : Test 2 n) (v : Point 2) :
    blockNorm M (F.compSubConstCLM ℂ (fun _ => v)) = blockNorm M F := by
  unfold blockNorm
  congr 2
  apply he (n+n) 1 (-v) (by simp)
  intro x
  simp only [clusterTensor_apply, conjugateTest_apply, SchwartzMap.compSubConstCLM_apply,
    Matrix.one_mulVec, sub_eq_add_neg, neg_zero, add_zero]
  rfl

private theorem uniform_pair_bound (hr : RepresentsFieldMoments μ M)
    (he : IsEuclideanInvariant M) (F : Test 2 n) (G : Test 2 m) (v : Point 2) :
    ‖M (n+m) (clusterTensor F G v)‖ ≤ blockNorm M F * blockNorm M G := by
  have h := pair_bound hr F (G.compSubConstCLM ℂ (fun _ => v))
  rw [blockNorm_translate he] at h
  have ht : clusterTensor F (G.compSubConstCLM ℂ (fun _ => v)) 0 = clusterTensor F G v := by
    ext x
    simp only [clusterTensor_apply, SchwartzMap.compSubConstCLM_apply, sub_zero]
    rfl
  rwa [ht] at h

private theorem equicontinuous_pair (hr : RepresentsFieldMoments μ M)
    (he : IsEuclideanInvariant M) (n m : ℕ) :
    Equicontinuous (fun v (x : Test 2 n × Test 2 m) => M (n+m) (clusterTensor x.1 x.2 v)) := by
  intro x
  let B (y : Test 2 n × Test 2 m) := blockNorm M (x.1 - y.1) * blockNorm M x.2 +
    blockNorm M y.1 * blockNorm M (x.2 - y.2)
  have hc : Continuous B :=
    (((continuous_blockNorm M n).comp (continuous_const.sub continuous_fst)).mul
      continuous_const).add (((continuous_blockNorm M n).comp continuous_fst).mul
        ((continuous_blockNorm M m).comp (continuous_const.sub continuous_snd)))
  have hb : Tendsto B (𝓝 x) (𝓝 0) := by
    simpa only [B, sub_self, blockNorm_zero, zero_mul, mul_zero, add_zero] using hc.tendsto x
  apply Metric.equicontinuousAt_of_continuity_modulus B hb
  apply Eventually.of_forall
  intro y v
  have ht : clusterTensor x.1 x.2 v - clusterTensor y.1 y.2 v =
      clusterTensor (x.1 - y.1) x.2 v + clusterTensor y.1 (x.2 - y.2) v := by
    ext z
    simp [sub_mul, mul_sub]
  rw [dist_eq_norm, ← map_sub, ht, map_add]
  exact (norm_add_le _ _).trans
    (add_le_add (uniform_pair_bound hr he _ _ v) (uniform_pair_bound hr he _ _ v))

end Uniform

section Cluster

variable {μ : FieldLaw} {M : MomentDistribution} {n m : ℕ}

private theorem pure_cluster (hr : RepresentsFieldMoments μ M)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ)
    {F : Test 2 n} {G : Test 2 m} {f : Fin n → RealTest} {g : Fin m → RealTest}
    (hf : IsRealTensor f F) (hg : IsRealTensor g G) :
    Tendsto (fun v => M (n+m) (clusterTensor F G v)) (cocompact (Point 2))
      (𝓝 (M n F * M m G)) := by
  let gv (v : Point 2) (i : Fin m) := (g i).compSubConstCLM ℝ v
  have ht (v : Point 2) : IsRealTensor (Fin.append f (gv v)) (clusterTensor F G v) := by
    intro x
    rw [clusterTensor_apply, hf, hg, Fin.prod_univ_add, Complex.ofReal_mul]
    simp only [Fin.append_left, Fin.append_right, gv, SchwartzMap.compSubConstCLM_apply]
  rw [hr.apply_realTensor hf, hr.apply_realTensor hg, ← Complex.ofReal_mul]
  have hl := hcl n m f g gv (fun _ _ _ => rfl)
  refine ((Complex.continuous_ofReal.tendsto _).comp hl).congr fun v => ?_
  rw [hr.apply_realTensor (ht v)]
  simp only [mixedMoment, Fin.prod_univ_add, Fin.append_left, Fin.append_right, Function.comp_apply]

private theorem span_cluster (hr : RepresentsFieldMoments μ M)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ)
    {F : Test 2 n} {G : Test 2 m} (hF : F ∈ tensorSpan n) (hG : G ∈ tensorSpan m) :
    Tendsto (fun v => M (n+m) (clusterTensor F G v)) (cocompact (Point 2))
      (𝓝 (M n F * M m G)) := by
  induction hF using Submodule.span_induction with
  | mem t ht =>
    obtain ⟨f, hf⟩ := ht
    induction hG using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨g, hg⟩ := hu
      exact pure_cluster hr hcl hf hg
    | zero => simp
    | add _ _ _ _ h₁ h₂ =>
      simpa only [clusterTensor_add_right, map_add, mul_add] using h₁.add h₂
    | smul c _ _ h =>
      simpa only [clusterTensor_smul_right, map_smul, smul_eq_mul, mul_left_comm (M n t) c]
        using h.const_mul c
  | zero => simp
  | add _ _ _ _ h₁ h₂ =>
    simpa only [clusterTensor_add_left, map_add, add_mul] using h₁.add h₂
  | smul c _ _ h =>
    simpa only [clusterTensor_smul_left, map_smul, smul_eq_mul, mul_assoc c] using h.const_mul c

/-- Arbitrary joint Schwartz blocks cluster in every direction at infinity. -/
theorem tendsto_clusterTensor (hr : RepresentsFieldMoments μ M)
    (he : IsEuclideanInvariant M) (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ)
    (F : Test 2 n) (G : Test 2 m) :
    Tendsto (fun v => M (n+m) (clusterTensor F G v)) (cocompact (Point 2))
      (𝓝 (M n F * M m G)) := by
  let P (x : Test 2 n × Test 2 m) :=
    Tendsto (fun v => M (n+m) (clusterTensor x.1 x.2 v)) (cocompact (Point 2))
      (𝓝 (M n x.1 * M m x.2))
  refine ((schwartzTensorDensity n).prod (schwartzTensorDensity m)).induction
    (P := P) (fun _ hx => span_cluster hr hcl hx.1 hx.2) ?_ (F, G)
  exact (equicontinuous_pair hr he n m).isClosed_setOfPred_tendsto
    (((M n).continuous.comp continuous_fst).mul ((M m).continuous.comp continuous_snd))

private theorem spatial_le_cocompact : spatialAtInfinity ≤ cocompact (Point 2) := by
  rw [← Metric.cobounded_eq_cocompact, ← tendsto_id', ← tendsto_norm_atTop_iff_cobounded]
  apply tendsto_atTop.mpr
  intro b
  rw [eventually_spatialAtInfinity_iff]
  refine ⟨2 * |b| + 1, by positivity, fun v _ h => ?_⟩
  have hb (i : Fin 2) : (v i.succ) ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (norm_le_pi_norm v i.succ) 2
  rw [Fin.sum_univ_two] at h
  change b ≤ ‖v‖
  by_contra! hlt
  have hsq := pow_le_pow_left₀ (norm_nonneg v) (hlt.le.trans (le_abs_self b)) 2
  nlinarith [hb 0, hb 1, abs_nonneg b]

/-- Spatial OS clustering on the original Schwinger family for every admissible
translated product. No support condition is imposed on either block. -/
theorem schwartzCluster (hr : RepresentsFieldMoments μ M) (he : IsEuclideanInvariant M)
    {S : SchwingerFamily 2} (hs : ∀ n (f : ZeroTest 2 n), S n f = M n f.val)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ) :
    QFTInfra.OsterwalderSchraderAxiom.E4.Schwartz S := by
  intro n m f g ε hε
  obtain ⟨R, hR, h⟩ := tendsto_spatialAtInfinity_iff.mp
    ((tendsto_clusterTensor hr he hcl f.val g.val).mono_left spatial_le_cocompact) ε hε
  refine ⟨R, hR, fun v hv hsep t ht u hu => ?_⟩
  have heq : u.val = clusterTensor f.val g.val v := by
    ext x
    rw [hu, ht, clusterTensor_apply]
  erw [hs, hs, hs, heq]
  exact h v hv hsep

/-- The original law, moment distributions and OS family satisfy the full
cluster condition on the same mesh in the chosen probe units. -/
theorem exists_cluster {ν : CriticalState} {p : NormalizationProbe} {N : ℕ → ℕ}
    (h : PositiveFourthLimit ν p N μ)
    (hcl : ConstructiveQFT.Model.Ising3D.PolynomialCluster μ) :
    ∃ (M : MomentDistribution) (S : OsterwalderSchraderFamily 2),
      RepresentsFieldMoments μ M ∧ IsEuclideanInvariant M ∧
      (∀ n (f : ZeroTest 2 n), S.S n f = M n f.val) ∧ LinearGrowth S.S ∧
      QFTInfra.OsterwalderSchraderAxiom.E4.Schwartz S.S := by
  obtain ⟨M, S, hr, he, hs, hg⟩ := h.qft.2.2.1
  exact ⟨M, S, hr, he, hs, hg, schwartzCluster hr he hs hcl⟩

end Cluster
end IsingI
end
