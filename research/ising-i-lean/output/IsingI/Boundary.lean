module

public import QFTInfra.WightmanAxiom.Analyticity
public import OSReconstruction.Wightman.Reconstruction.ForwardTubeDistributions
public import OSReconstruction.SCV.LocalBoundaryUniqueness

/-!
# Uniqueness of the forward-tube kernel

Products of compact tests suffice for boundary uniqueness. A cutoff in each
coordinate localizes every positive slice, so no growth bound is needed.
Banach–Steinhaus permits the tests to move along an affine complex line.
One-variable uniqueness then gives vanishing on the entire slice.
-/

@[expose] public section
noncomputable section

namespace IsingI

open QFTInfra.Foundation QFTInfra.Foundation.Tube QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom
open MeasureTheory Filter
open scoped Topology

variable {n : ℕ}

theorem openFutureCone_iff (x : Point 2) :
    x ∈ openFutureCone 2 ↔ InOpenForwardCone 2 x := by
  have hsq : square x = MinkowskiSpace.minkowskiNormSq 2 x := by
    simp only [square, metric, dotProduct, Matrix.mulVec_diagonal,
      MinkowskiSpace.minkowskiNormSq, MinkowskiSpace.minkowskiInner,
      MinkowskiSpace.metricSignature]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [openFutureCone, Set.mem_ofPred_eq, InOpenForwardCone, hsq, gt_iff_lt]

theorem forwardDirection_iff (y : Config 2 n) :
    ForwardDirection y ↔ y ∈ ForwardConeAbs 2 n := by
  simp only [ForwardDirection, ForwardConeAbs, Set.mem_ofPred_eq]
  apply forall_congr'
  intro k
  by_cases hk : k.val = 0 <;> simp [hk, openFutureCone_iff]
  rfl

theorem forwardTube_eq (n : ℕ) : forwardTube 2 n = ForwardTube 2 n := by
  rw [forwardTube_eq_imPreimage]
  exact Set.ext fun z => forwardDirection_iff _

/-- Positive scaling preserves the imaginary direction of a tube slice. -/
theorem approach_mem_forwardTube {η : Config 2 n} (hη : ForwardDirection η)
    {ε : ℝ} (hε : 0 < ε) (x : Config 2 n) : approach x η ε ∈ forwardTube 2 n := by
  change ForwardDirection (fun i μ => (approach x η ε i μ).im)
  have him : (fun i μ => (approach x η ε i μ).im) = ε • η := by
    funext i μ
    simp [approach]
  rw [him, forwardDirection_iff]
  exact forwardConeAbs_smul 2 n ε hε η ((forwardDirection_iff η).mp hη)

/-- Positive slices are continuous on the whole real configuration space. -/
theorem continuous_approach_slice {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x => F (approach x η ε)) := by
  refine hF.continuousOn.comp_continuous (f := fun x => approach x η ε) ?_ ?_
  · unfold approach
    fun_prop
  · exact approach_mem_forwardTube hη hε

/-- Positive slices always pair integrably with compact tests. -/
theorem integrable_approach_compact {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η) {ε : ℝ} (hε : 0 < ε)
    {f : Test 2 n} (hf : HasCompactSupport (f : Config 2 n → ℂ)) :
    Integrable (fun x => F (approach x η ε) * f x) :=
  ((continuous_approach_slice hF hη hε).mul f.continuous).integrable_of_hasCompactSupport
    hf.mul_left

private abbrev OneTest := SchwartzMap (Point 2) ℂ

private theorem product_support {f : Fin n → OneTest}
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ)) :
    HasCompactSupport (fun x : Config 2 n => ∏ i, f i (x i)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun i => (hf i).isCompact)) ?_
  intro x hx
  rw [Set.mem_univ_pi]
  intro i
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))

/-- Compact one-point tests give a compactly supported joint Schwartz test. -/
theorem exists_compact_tensor (f : Fin n → SchwartzMap (Point 2) ℂ)
    (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ)) :
    ∃ H : Test 2 n, (∀ x, H x = ∏ i, f i (x i)) ∧
      HasCompactSupport (H : Config 2 n → ℂ) := by
  have hd : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) (fun x : Config 2 n => ∏ i, f i (x i)) :=
    contDiff_prod fun i _ => ((f i).smooth ⊤).comp (contDiff_apply ℝ _ i)
  exact ⟨(product_support hf).toSchwartzMap hd, fun _ => rfl, product_support hf⟩

private theorem exists_coordinate_clm (i : Fin n)
    (k : Config 2 n → ℂ) (hc : Continuous k) (hs : HasCompactSupport k) :
    ∃ T : OneTest →L[ℝ] ℂ, ∀ f : OneTest, T f = ∫ x, k x * f (x i) := by
  have hint (f : OneTest) : Integrable (fun x => k x * f (x i)) :=
    (hc.mul (f.continuous.comp (continuous_apply i))).integrable_of_hasCompactSupport
      hs.mul_right
  suffices ∃ T : OneTest →L[ℂ] ℂ, ∀ f : OneTest, T f = ∫ x, k x * f (x i) by
    obtain ⟨T, hT⟩ := this
    exact ⟨T.restrictScalars ℝ, hT⟩
  refine ⟨SchwartzMap.mkCLMtoNormedSpace (𝕜 := ℂ)
    (fun f : OneTest => ∫ x, k x * f (x i)) ?_ ?_ ?_, fun f => rfl⟩
  · intro f g
    simpa [mul_add] using integral_add (hint f) (hint g)
  · intro a f
    change (∫ x, k x * (a * f (x i))) = a * ∫ x, k x * f (x i)
    rw [← integral_const_mul]
    simp_rw [mul_left_comm _ a]
  · refine ⟨{(0, 0)}, ∫ x, ‖k x‖, integral_nonneg (fun _ => norm_nonneg _), fun f => ?_⟩
    have hi : Integrable k := hc.integrable_of_hasCompactSupport hs
    calc
      ‖∫ x, k x * f (x i)‖ ≤ ∫ x, ‖k x‖ * SchwartzMap.seminorm ℂ 0 0 f := by
        refine norm_integral_le_of_norm_le (hi.norm.mul_const _) ?_
        filter_upwards with x
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left
          (by simpa using SchwartzMap.le_seminorm ℂ 0 0 f (x i)) (norm_nonneg _)
      _ = _ := by simp [integral_mul_const]

private theorem exists_product_clm (i : Fin n) (f : Fin n → OneTest)
    (k : Config 2 n → ℂ) (hc : Continuous k) (hs : HasCompactSupport k) :
    ∃ T : OneTest →L[ℝ] ℂ, ∀ φ : OneTest,
      T φ = ∫ x, k x * ∏ j, Function.update f i φ j (x j) := by
  let s := Finset.univ.erase i
  have hp : Continuous (fun x : Config 2 n => ∏ j ∈ s, f j (x j)) :=
    continuous_finsetProd s fun j _ => (f j).continuous.comp (continuous_apply j)
  obtain ⟨T, hT⟩ := exists_coordinate_clm i _ (hc.mul hp) hs.mul_right
  refine ⟨T, fun φ => ?_⟩
  rw [hT]
  apply integral_congr_ae
  filter_upwards with x
  rw [← Finset.prod_erase_mul Finset.univ (fun j => Function.update f i φ j (x j))
    (Finset.mem_univ i), Function.update_self, Pi.mul_apply, mul_assoc]
  congr 2
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- For a family of compactly supported kernels, convergence on fixed products
persists under simultaneous Schwartz convergence of every factor. Apply
Banach–Steinhaus once for each coordinate, keeping the previous factors moving. -/
private theorem tendsto_product_pairing {α : Type} {l : Filter α} [l.IsCountablyGenerated]
    {K : α → Config 2 n → ℂ} (hc : ∀ a, Continuous (K a))
    (hs : ∀ a, HasCompactSupport (K a))
    (hb : ∀ f : Fin n → OneTest,
      Tendsto (fun a => ∫ x, K a x * ∏ i, f i (x i)) l (𝓝 0))
    (u : α → Fin n → OneTest) (u₀ : Fin n → OneTest)
    (hu : ∀ i, Tendsto (fun a => u a i) l (𝓝 (u₀ i))) :
    Tendsto (fun a => ∫ x, K a x * ∏ i, u a i (x i)) l (𝓝 0) := by
  let p (a : α) (f : Fin n → OneTest) := ∫ x, K a x * ∏ i, f i (x i)
  let b (s : Finset (Fin n)) (f : Fin n → OneTest) (a : α) (i : Fin n) :=
    if i ∈ s then u a i else f i
  have hind (s : Finset (Fin n)) : ∀ f : Fin n → OneTest,
      Tendsto (fun a => p a (b s f a)) l (𝓝 0) := by
    induction s using Finset.induction_on with
    | empty => intro f; simpa [b, p] using hb f
    | @insert i s hi ih =>
      intro f
      choose T hT using fun a => exists_product_clm i (b s f a) (K a) (hc a) (hs a)
      have hT' (a : α) (φ : OneTest) :
          T a φ = p a (Function.update (b s f a) i φ) := hT a φ
      have hfix (φ : OneTest) : Tendsto (fun a => T a φ) l (𝓝 0) := by
        refine (ih (Function.update f i φ)).congr' ?_
        filter_upwards with a
        rw [hT']
        congr 1
        funext j
        by_cases hj : j = i
        · subst j
          simp [b, hi]
        · simp [b, Function.update_of_ne hj]
      refine (SchwartzMap.tempered_apply_tendsto_zero_of_tendsto_filter hfix (hu i)).congr' ?_
      filter_upwards with a
      rw [hT']
      congr 1
      funext j
      by_cases hj : j = i
      · subst j
        simp [b]
      · simp [b, hj]
  simpa [p, b] using hind Finset.univ u₀

private theorem exists_translation_cutoff {f : OneTest}
    (hf : HasCompactSupport (f : Point 2 → ℂ)) (y : Point 2) :
    ∃ χ : OneTest, HasCompactSupport (χ : Point 2 → ℂ) ∧
      ∀ a : ℝ, |a| ≤ 2 → ∀ x, χ x * f (x + -(a • y)) = f (x + -(a • y)) := by
  obtain ⟨R, hR⟩ := hf.isCompact.isBounded.subset_closedBall 0
  let r := max R 1 + 2 * ‖y‖
  have hr : 0 < r := by
    unfold r
    exact add_pos_of_pos_of_nonneg (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      (by positivity)
  let β : ContDiffBump (0 : Point 2) := ⟨r, r + 1, hr, by linarith⟩
  have hc : HasCompactSupport (fun x => (β x : ℂ)) :=
    β.hasCompactSupport.comp_left Complex.ofReal_zero
  let χ : OneTest := hc.toSchwartzMap
    ((Complex.ofRealCLM.contDiff.of_le le_top).comp β.contDiff)
  refine ⟨χ, hc, fun a ha x => ?_⟩
  by_cases hx : f (x + -(a • y)) = 0
  · simp [hx]
  have hdist : ‖x + -(a • y)‖ ≤ R := by
    simpa using hR (subset_tsupport _ (show x + -(a • y) ∈ Function.support f from hx))
  have hmem : x ∈ Metric.closedBall 0 β.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    calc
      ‖x‖ = ‖x + -(a • y) + a • y‖ := by rw [add_assoc, neg_add_cancel, add_zero]
      _ ≤ ‖x + -(a • y)‖ + ‖a • y‖ := norm_add_le _ _
      _ ≤ max R 1 + 2 * ‖y‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        exact add_le_add (hdist.trans (le_max_left _ _))
          (mul_le_mul_of_nonneg_right ha (norm_nonneg _))
  have hχ : χ x = 1 := by
    change (β x : ℂ) = 1
    rw [β.one_of_mem_closedBall hmem, Complex.ofReal_one]
  rw [hχ, one_mul]

private theorem tendsto_translated_product {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η)
    (hb : ∀ f : Fin n → OneTest, (∀ i, HasCompactSupport (f i : Point 2 → ℂ)) →
      Tendsto (fun ε : ℝ => ∫ x : Config 2 n, F (approach x η ε) * ∏ i, f i (x i))
        (𝓝[>] 0) (𝓝 0))
    (f : Fin n → OneTest) (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ))
    (a : ℝ) (ha : |a| < 2) :
    Tendsto (fun w : ℂ => ∫ x : Config 2 n, F (approach x η w.im) *
      ∏ i, f i (x i + -(w.re • η i))) (𝓝[EOW.UpperHalfPlane] (a : ℂ)) (𝓝 0) := by
  let l := 𝓝[EOW.UpperHalfPlane] (a : ℂ)
  have him : Tendsto (fun w : ℂ => w.im) l (𝓝[>] 0) := by
    exact Complex.continuous_im.continuousAt.continuousWithinAt.tendsto_nhdsWithin
      (show Set.MapsTo Complex.im EOW.UpperHalfPlane (Set.Ioi 0) from fun _ h => h)
  choose χ hχ hc using fun i => exists_translation_cutoff (hf i) (η i)
  let K (w : ℂ) : Config 2 n → ℂ :=
    if 0 < w.im then fun x => F (approach x η w.im) * ∏ i, χ i (x i) else 0
  have hKc (w : ℂ) : Continuous (K w) := by
    unfold K
    split_ifs with hw
    · exact (continuous_approach_slice hF hη hw).mul
        (continuous_finsetProd _ fun i _ => (χ i).continuous.comp (continuous_apply i))
    · exact continuous_const
  have hKs (w : ℂ) : HasCompactSupport (K w) := by
    unfold K
    split_ifs
    · exact (product_support hχ).mul_left
    · exact HasCompactSupport.zero
  have hpoint (φ : Fin n → OneTest) :
      Tendsto (fun w => ∫ x, K w x * ∏ i, φ i (x i)) l (𝓝 0) := by
    let ψ (i : Fin n) : OneTest := SchwartzMap.smulLeftCLM ℂ (χ i) (φ i)
    have hψ (i : Fin n) : (ψ i : Point 2 → ℂ) = fun t => χ i t * φ i t := by
      funext t
      exact SchwartzMap.smulLeftCLM_apply_apply (χ i).hasTemperateGrowth (φ i) t
    have hcomp (i : Fin n) : HasCompactSupport (ψ i : Point 2 → ℂ) := by
      rw [hψ i]
      exact (hχ i).mul_right
    refine ((hb ψ hcomp).comp him).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with w hw
    have hw' : 0 < w.im := hw
    simp only [Function.comp_apply, hψ, K, hw', ite_true, Finset.prod_mul_distrib, mul_assoc]
  let u (w : ℂ) (i : Fin n) := SCV.translateSchwartz (-(w.re • η i)) (f i)
  have hu (i : Fin n) : Tendsto (fun w => u w i) l (𝓝 (u a i)) := by
    have hr : Continuous (fun w : ℂ => -(w.re • η i)) :=
      (Complex.continuous_re.smul continuous_const).neg
    exact (SCV.tendsto_translateSchwartz_nhds_of_isCompactSupport (f i) (hf i) _).comp
      ((hr.tendsto (a : ℂ)).mono_left nhdsWithin_le_nhds)
  refine (tendsto_product_pairing hKc hKs hpoint u (u a) hu).congr' ?_
  have hsmall : ∀ᶠ w : ℂ in l, |w.re| < 2 :=
    nhdsWithin_le_nhds ((Complex.continuous_re.abs.tendsto (a : ℂ)) (Iio_mem_nhds ha))
  filter_upwards [self_mem_nhdsWithin, hsmall] with w hw hwr
  have hw' : 0 < w.im := hw
  apply integral_congr_ae
  filter_upwards with x
  simp only [K, hw', ite_true, mul_assoc, ← Finset.prod_mul_distrib, u,
    SCV.translateSchwartz_apply, hc _ _ hwr.le]

private def sliceLine (η : Config 2 n) (w : ℂ) (x : Config 2 n) : ComplexConfig 2 n :=
  fun i μ => (x i μ : ℂ) + w * (η i μ : ℂ)

/-- A product test gives a compact real mollifier on the flattened tube.
Restricting the mollification to a line in an admissible direction gives
a holomorphic function of one complex variable. -/
private theorem differentiableOn_product_line {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η)
    (f : Fin n → OneTest) (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ)) :
    DifferentiableOn ℂ
      (fun w : ℂ => ∫ x : Config 2 n, F (sliceLine η w x) * ∏ i, f i (x i))
      EOW.UpperHalfPlane := by
  rw [forwardTube_eq] at hF
  let e := flattenCLEquiv n 3
  let eR := flattenCLEquivReal n 3
  obtain ⟨p, hp, hpc⟩ := exists_compact_tensor f hf
  let ψ : SchwartzMap (Fin (n * 3) → ℝ) ℂ :=
    (hpc.comp_homeomorph eR.symm.toHomeomorph).toSchwartzMap
      ((p.smooth ⊤).comp eR.symm.contDiff)
  have hψ : HasCompactSupport (ψ : (Fin (n * 3) → ℝ) → ℂ) :=
    hpc.comp_homeomorph eR.symm.toHomeomorph
  have hM := SCV.differentiableOn_realMollify_tubeDomain
    (forwardConeFlat_isOpen 2 n) (differentiableOn_flatten hF) ψ hψ
  let line (w : ℂ) (i : Fin (n * 3)) := w * (eR η i : ℂ)
  have hd : Differentiable ℂ line :=
    fun w => differentiableAt_pi.mpr fun _ => differentiableAt_id.mul (differentiableAt_const _)
  have hm : Set.MapsTo line EOW.UpperHalfPlane (SCV.TubeDomain (ForwardConeFlat 2 n)) := by
    intro w hw
    change (fun i => (line w i).im) ∈ ForwardConeFlat 2 n
    have him : (fun i => (line w i).im) = w.im • eR η := by
      funext i
      simp [line]
    rw [him]
    exact forwardConeFlat_isCone 2 n w.im hw _ ⟨η, (forwardDirection_iff η).mp hη, rfl⟩
  refine (hM.comp hd.differentiableOn hm).congr ?_
  intro w _
  rw [Function.comp_apply, integral_flatten_change_of_variables n 3]
  apply integral_congr_ae
  filter_upwards with x
  have he : e.symm (line w + SCV.realEmbed (eR x)) = sliceLine η w x := by
    funext i μ
    simp only [e, eR, sliceLine, line, SCV.realEmbed, flattenCLEquiv_symm_apply,
      Pi.add_apply, flattenCLEquivReal_apply, Equiv.symm_apply_apply, add_comm]
  change F (sliceLine η w x) * (∏ i, f i (x i)) =
    F (e.symm (line w + SCV.realEmbed (eR x))) * p (eR.symm (eR x))
  rw [he, eR.symm_apply_apply, hp]

private theorem product_pairing_at_one_zero {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    {η : Config 2 n} (hη : ForwardDirection η)
    (hb : ∀ f : Fin n → OneTest, (∀ i, HasCompactSupport (f i : Point 2 → ℂ)) →
      Tendsto (fun ε : ℝ => ∫ x : Config 2 n, F (approach x η ε) * ∏ i, f i (x i))
        (𝓝[>] 0) (𝓝 0))
    (f : Fin n → OneTest) (hf : ∀ i, HasCompactSupport (f i : Point 2 → ℂ)) :
    (∫ x : Config 2 n, F (approach x η 1) * ∏ i, f i (x i)) = 0 := by
  let g (w : ℂ) := ∫ x : Config 2 n, F (sliceLine η w x) * ∏ i, f i (x i)
  have hg : DifferentiableOn ℂ g EOW.UpperHalfPlane :=
    differentiableOn_product_line hF hη f hf
  have htrace : ∀ a : ℝ, |a| < 2 → Tendsto g (𝓝[EOW.UpperHalfPlane] (a : ℂ)) (𝓝 0) := by
    intro a ha
    refine (tendsto_translated_product hF hη hb f hf a ha).congr' ?_
    filter_upwards with w
    rw [← integral_add_right_eq_self
      (fun x : Config 2 n => F (approach x η w.im) * ∏ i, f i (x i + -(w.re • η i)))
      (w.re • η)]
    unfold g
    apply integral_congr_ae
    filter_upwards with x
    have harg : approach (x + w.re • η) η w.im = sliceLine η w x := by
      funext i μ
      apply Complex.ext <;> simp [approach, sliceLine]
    simp only [harg, Pi.add_apply, Pi.smul_apply, add_neg_cancel_right]
  have hz := SCV.local_uniqueness_of_boundary_zero (by norm_num : (0 : ℝ) < 2)
    (hg.mono Set.inter_subset_right) htrace Complex.I (by simp [EOW.UpperHalfPlane])
  have he (x : Config 2 n) : sliceLine η Complex.I x = approach x η 1 := by
    funext i μ
    simp [sliceLine, approach, mul_comm]
  simpa only [g, he] using hz

/-- Products of compact smooth tests separate continuous functions. At a
nonzero value, rotate the function by a constant and use a nonnegative
product of bumps supported where its real part stays positive. -/
theorem eq_zero_of_product_integral_zero {g : Config 2 n → ℂ} (hg : Continuous g)
    (hzero : ∀ f : Fin n → SchwartzMap (Point 2) ℂ,
      (∀ i, HasCompactSupport (f i : Point 2 → ℂ)) →
      (∫ x : Config 2 n, g x * ∏ i, f i (x i)) = 0) (x₀ : Config 2 n) :
    g x₀ = 0 := by
  by_contra hn
  let c := starRingEnd ℂ (g x₀)
  have hpos : 0 < (g x₀ * c).re := by
    simpa only [c, Complex.mul_conj, Complex.ofReal_re] using Complex.normSq_pos.mpr hn
  have hopen : IsOpen {x | 0 < (g x * c).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (hg.mul_const c))
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x₀ hpos
  let β (i : Fin n) : ContDiffBump (x₀ i) := ⟨r / 2, r, half_pos hr, half_lt_self hr⟩
  have hcomp (i : Fin n) : HasCompactSupport (fun t => (β i t : ℂ)) :=
    (β i).hasCompactSupport.comp_left Complex.ofReal_zero
  let f (i : Fin n) : OneTest := (hcomp i).toSchwartzMap
    ((Complex.ofRealCLM.contDiff.of_le le_top).comp (β i).contDiff)
  have hf (i : Fin n) : HasCompactSupport (f i : Point 2 → ℂ) := hcomp i
  let p (x : Config 2 n) := ∏ i, f i (x i)
  have hp : Continuous p :=
    continuous_finsetProd _ fun i _ => (f i).continuous.comp (continuous_apply i)
  have hpc : HasCompactSupport p := product_support hf
  let q (x : Config 2 n) := (g x * p x) * c
  have hqc : Continuous q := (hg.mul hp).mul_const c
  have hqs : HasCompactSupport q :=
    (hpc.mul_left (f := g)).mul_right (f' := fun _ => c)
  have hqr (x : Config 2 n) : (q x).re = (g x * c).re * ∏ i, β i (x i) := by
    have hp' : p x = ((∏ i, β i (x i) : ℝ) : ℂ) :=
      (Complex.ofReal_prod _ _).symm
    unfold q
    rw [mul_right_comm, hp', Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
  have hnn : 0 ≤ (fun x => (q x).re) := by
    intro x
    change 0 ≤ (q x).re
    rw [hqr]
    by_cases hz : ∏ i, β i (x i) = 0
    · rw [hz, mul_zero]
    have hxr : x ∈ Metric.ball x₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro i
      have hi : x i ∈ Function.support (β i) :=
        Finset.prod_ne_zero_iff.mp hz i (Finset.mem_univ i)
      rw [(β i).support_eq] at hi
      exact hi
    exact mul_nonneg (le_of_lt (hball hxr)) (Finset.prod_nonneg fun i _ => (β i).nonneg)
  have hne : (q x₀).re ≠ 0 := by
    rw [hqr]
    exact (mul_pos hpos (Finset.prod_pos fun i _ =>
      (β i).pos_of_mem_ball (Metric.mem_ball_self hr))).ne'
  have hstrict : 0 < ∫ x, (q x).re :=
    (Complex.continuous_re.comp hqc).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (hqs.comp_left Complex.zero_re) hnn hne
  have hz : (∫ x, q x) = 0 := by
    unfold q p
    rw [integral_mul_const, hzero f hf, zero_mul]
  have hi : (∫ x, (q x).re) = 0 :=
    (integral_re (hqc.integrable_of_hasCompactSupport hqs)).trans (by rw [hz]; rfl)
  exact hstrict.ne' hi

/-- Distributional uniqueness already holds if one only knows boundary
limits against tensor products of compactly supported one-point tests. -/
theorem eq_zero_of_boundary_prod_zero {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : ∀ (f : Fin n → SchwartzMap (Point 2) ℂ),
      (∀ i, HasCompactSupport (f i : Point 2 → ℂ)) →
      ∀ η : Config 2 n, ForwardDirection η →
        Tendsto (fun ε : ℝ => ∫ x : Config 2 n, F (approach x η ε) * ∏ i, f i (x i))
          (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ forwardTube 2 n, F z = 0 := by
  intro z hz
  let η : Config 2 n := fun i μ => (z i μ).im
  let x₀ : Config 2 n := fun i μ => (z i μ).re
  have hη : ForwardDirection η := hz
  have he : approach x₀ η 1 = z := by
    funext i μ
    simp [approach, x₀, η, Complex.re_add_im]
  have h := eq_zero_of_product_integral_zero
    (continuous_approach_slice hF hη zero_lt_one)
    (product_pairing_at_one_zero hF hη (fun f hf => hb f hf η hη)) x₀
  rwa [he] at h

/-- Compact tests determine the kernel without any growth hypothesis. -/
theorem eq_zero_of_boundary_compact_zero {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : ∀ (f : Test 2 n), HasCompactSupport (f : Config 2 n → ℂ) →
      ∀ η : Config 2 n, ForwardDirection η →
        Tendsto (fun ε : ℝ => ∫ x : Config 2 n, F (approach x η ε) * f x)
          (𝓝[>] 0) (𝓝 0)) :
    ∀ z ∈ forwardTube 2 n, F z = 0 := by
  refine eq_zero_of_boundary_prod_zero hF ?_
  intro f hf η hη
  obtain ⟨H, hH, hc⟩ := exists_compact_tensor f hf
  simpa only [hH] using hb H hc η hη

/-- A zero distributional boundary value determines the zero kernel. -/
theorem eq_zero_of_boundary_zero {F : ComplexConfig 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hb : HasBoundaryValue F 0) : ∀ z ∈ forwardTube 2 n, F z = 0 :=
  eq_zero_of_boundary_compact_zero hF (fun f _ => hb f)

/-- Equality of boundary values determines the kernel throughout the tube. -/
theorem eq_of_boundary_eq {F G : ComplexConfig 2 n → ℂ} {w : Test 2 n → ℂ}
    (hF : DifferentiableOn ℂ F (forwardTube 2 n))
    (hG : DifferentiableOn ℂ G (forwardTube 2 n))
    (hbF : HasBoundaryValue F w) (hbG : HasBoundaryValue G w) :
    ∀ z ∈ forwardTube 2 n, F z = G z := by
  intro z hz
  apply sub_eq_zero.mp
  refine eq_zero_of_boundary_compact_zero (hF.sub hG) ?_ z hz
  intro f hf η hη
  have h := (hbF f η hη).sub (hbG f η hη)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  rw [← integral_sub (integrable_approach_compact hF hη hε hf)
    (integrable_approach_compact hG hη hε hf)]
  simp only [Pi.sub_apply, sub_mul]

end IsingI
end
