module

public import NonzeroQFT.Magnetization
public import NonzeroQFT.MirrorLimit
public import ConstructiveQFT.Model.Ising3D.ScalingLimit.Foundation.Limit

/-! Reflection positivity of polynomial observables of the smeared lattice field. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter MeasureTheory
open scoped Topology

/-- A finite sum of products of real smeared fields with complex coefficients.
The degree may vary between summands. -/
def mirrorPolynomialEval {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest) (ω : TemperedField) : ℂ :=
  ∑ i, c i * ((∏ j, ω (f i j) : ℝ) : ℂ)

/-- The pairing between a polynomial in the tests `f` and its counterpart in the reflected
tests `g`, with complex conjugation on the latter. -/
def mirrorPolynomialPair (μ : FieldLaw) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f g : (i : Fin k) → Fin (n i) → RealTest) : ℂ :=
  ∫ ω, star (mirrorPolynomialEval c g ω) * mirrorPolynomialEval c f ω ∂μ.toMeasure

private theorem continuous_mirrorPolynomialEval {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f : (i : Fin k) → Fin (n i) → RealTest) :
    Continuous (mirrorPolynomialEval c f) := by
  unfold mirrorPolynomialEval
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_finsetProd _ fun j _ => continuous_eval_const (f i j)))

private theorem lattice_eval_depends (m : LatticeMirror) (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a)
    {f : RealTest} (hf : ∀ z, m.height z ≤ 0 → f (latticePoint a z) = 0)
    {σ τ : SpinConfiguration} (hστ : ∀ z, 0 < m.height z → σ z = τ z) :
    normalizedMagnetization ν p a σ f = normalizedMagnetization ν p a τ f := by
  unfold normalizedMagnetization
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f =
    (normalization ν p a)⁻¹ * rawMagnetization a τ f
  rw [rawMagnetization_apply_eq_tsum ha, rawMagnetization_apply_eq_tsum ha]
  congr 1
  apply tsum_congr
  intro z
  by_cases hz : 0 < m.height z
  · simp only [spinValue, hστ z hz]
  · rw [hf z (le_of_not_gt hz), mul_zero, mul_zero]

private theorem lattice_eval_reflect (m : LatticeMirror) (ν : ProbabilityMeasure SpinConfiguration)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a)
    {f g : RealTest} (hg : ∀ z, g (latticePoint a z) = f (latticePoint a (m.site z)))
    (σ : SpinConfiguration) :
    normalizedMagnetization ν p a σ g = normalizedMagnetization ν p a (σ ∘ m.site) f := by
  unfold normalizedMagnetization
  change (normalization ν p a)⁻¹ * rawMagnetization a σ g =
    (normalization ν p a)⁻¹ * rawMagnetization a (σ ∘ m.site) f
  rw [rawMagnetization_apply_eq_tsum ha, rawMagnetization_apply_eq_tsum ha]
  congr 1
  rw [← m.site.tsum_eq (fun z => (a ^ 3 * spinValue σ z) * g (latticePoint a z))]
  apply tsum_congr
  intro z
  rw [hg, m.invol]
  rfl

/-- Spin reflection positivity gives nonnegative polynomial pairings at the fixed positive
mesh, for probes supported on the positive lattice half-space. -/
theorem LatticeMirror.cutoff_mirrorPolynomialPair_nonnegative {m : LatticeMirror}
    {ν : ProbabilityMeasure SpinConfiguration}
    (hRP : m.SpinReflectionPositive ν)
    (p : NormalizationProbe) {a : ℝ} (ha : 0 < a) {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (f g : (i : Fin k) → Fin (n i) → RealTest)
    (hf : ∀ i j z, m.height z ≤ 0 → f i j (latticePoint a z) = 0)
    (hg : ∀ i j z, g i j (latticePoint a z) = f i j (latticePoint a (m.site z))) :
    let q := mirrorPolynomialPair (probeFieldLaw ν p a) c f g
    q.im = 0 ∧ 0 ≤ q.re := by
  let W := normalizedMagnetization ν p a
  let A := mirrorPolynomialEval c f ∘ W
  have hW : Continuous W :=
    (continuous_const_smul _).comp (continuous_rawMagnetization ha)
  have hA : Continuous A := (continuous_mirrorPolynomialEval c f).comp hW
  have hdepend (σ τ : SpinConfiguration) (hστ : ∀ z, 0 < m.height z → σ z = τ z) :
      A σ = A τ := by
    change mirrorPolynomialEval c f (W σ) = mirrorPolynomialEval c f (W τ)
    unfold mirrorPolynomialEval
    refine Finset.sum_congr rfl fun i _ => ?_
    apply congrArg (fun x : ℝ => c i * (x : ℂ))
    exact Finset.prod_congr rfl fun j _ => lattice_eval_depends m ν p ha (hf i j) hστ
  have hreflect (σ : SpinConfiguration) :
      mirrorPolynomialEval c g (W σ) = A (σ ∘ m.site) := by
    change mirrorPolynomialEval c g (W σ) = mirrorPolynomialEval c f (W (σ ∘ m.site))
    unfold mirrorPolynomialEval
    refine Finset.sum_congr rfl fun i _ => ?_
    apply congrArg (fun x : ℝ => c i * (x : ℂ))
    exact Finset.prod_congr rfl fun j _ => lattice_eval_reflect m ν p ha (hg i j) σ
  have hcont : Continuous (fun ω : TemperedField =>
      star (mirrorPolynomialEval c g ω) * mirrorPolynomialEval c f ω) :=
    (continuous_star.comp (continuous_mirrorPolynomialEval c g)).mul
      (continuous_mirrorPolynomialEval c f)
  have hpair : mirrorPolynomialPair (probeFieldLaw ν p a) c f g =
      ∫ σ, star (A (σ ∘ m.site)) * A σ ∂ν.toMeasure := by
    unfold mirrorPolynomialPair probeFieldLaw
    rw [ProbabilityMeasure.toMeasure_map, integral_map hW.measurable.aemeasurable
      hcont.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with σ
    rw [hreflect σ]
    rfl
  dsimp only
  rw [hpair]
  exact hRP A hA hdepend

/-- Expand a polynomial pairing into finitely many mixed moments. -/
theorem mirrorPolynomialPair_eq_sum (μ : FieldLaw)
    (hInt : ∀ (m : ℕ) (h : Fin m → RealTest),
      Integrable (fun ω : TemperedField => ∏ i, ω (h i)) μ.toMeasure)
    {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f g : (i : Fin k) → Fin (n i) → RealTest) :
    mirrorPolynomialPair μ c f g =
      ∑ i, ∑ j, (star (c i) * c j) * (mixedMoment μ (Fin.append (g i) (f j)) : ℂ) := by
  let term (i j : Fin k) (ω : TemperedField) : ℂ :=
    (star (c i) * c j) * ((∏ l, ω (Fin.append (g i) (f j) l) : ℝ) : ℂ)
  have hterm (i j : Fin k) : Integrable (term i j) μ.toMeasure :=
    (Complex.ofRealCLM.integrable_comp (hInt _ (Fin.append (g i) (f j)))).const_mul _
  unfold mirrorPolynomialPair
  calc
    _ = ∫ ω, ∑ i, ∑ j, term i j ω ∂μ.toMeasure := by
      apply integral_congr_ae
      filter_upwards with ω
      change starRingEnd ℂ (mirrorPolynomialEval c g ω) * mirrorPolynomialEval c f ω = _
      unfold mirrorPolynomialEval
      rw [map_sum, Fintype.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      rw [map_mul, Complex.conj_ofReal]
      simp only [Fin.prod_univ_add, Fin.append_left, Fin.append_right, Complex.ofReal_mul]
      change _ = starRingEnd ℂ (c i) * c j * _
      ring
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hterm i j))]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ (fun j _ => hterm i j)]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term, mixedMoment]
      rw [integral_const_mul, integral_complex_ofReal]

/-- Convergence of mixed moments implies convergence of every fixed polynomial pairing. -/
theorem tendsto_mirrorPolynomialPair {ν : ProbabilityMeasure SpinConfiguration}
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν p a μ) {k : ℕ} {n : Fin k → ℕ} (c : Fin k → ℂ)
    (f g : (i : Fin k) → Fin (n i) → RealTest) :
    Tendsto (fun j => mirrorPolynomialPair (probeFieldLaw ν p (a j)) c f g)
      atTop (𝓝 (mirrorPolynomialPair μ c f g)) := by
  have hcutoff (j : ℕ) := mirrorPolynomialPair_eq_sum (probeFieldLaw ν p (a j))
    (fun m h => (hm m h).2.1 j) c f g
  have hlimit := mirrorPolynomialPair_eq_sum μ (fun m h => (hm m h).1) c f g
  simp_rw [hcutoff, hlimit]
  refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
  exact ((Complex.continuous_ofReal.tendsto _).comp
    (hm _ (Fin.append (g i) (f j))).2.2).const_mul _


/-- Reflection positivity of a fixed polynomial in real probes passes to a mixed-moment
limit when the probes satisfy the half-space and reflection relations eventually. -/
theorem LatticeMirror.tangent_mirrorPolynomialPair_nonnegative {m : LatticeMirror}
    {ν : ProbabilityMeasure SpinConfiguration} (hRP : m.SpinReflectionPositive ν)
    {p : NormalizationProbe} {a : ℕ → ℝ} {μ : FieldLaw}
    (hm : ProbeMomentsConverge ν p a μ) {k : ℕ} {n : Fin k → ℕ}
    (c : Fin k → ℂ) (f g : (i : Fin k) → Fin (n i) → RealTest)
    (hfg : ∀ᶠ t in atTop, 0 < a t ∧
      (∀ i j z, m.height z ≤ 0 → f i j (latticePoint (a t) z) = 0) ∧
      (∀ i j z, g i j (latticePoint (a t) z) = f i j (latticePoint (a t) (m.site z)))) :
    let q := mirrorPolynomialPair μ c f g
    q.im = 0 ∧ 0 ≤ q.re := by
  have hq := tendsto_mirrorPolynomialPair hm c f g
  have hev := hfg.mono fun _ ⟨ha, hf, hg⟩ =>
    LatticeMirror.cutoff_mirrorPolynomialPair_nonnegative hRP p ha c f g hf hg
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique_of_eventuallyEq
      (Complex.continuous_im.continuousAt.tendsto.comp hq) tendsto_const_nhds
      (hev.mono fun _ h => h.1)
  · exact ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
      (hev.mono fun _ h => h.2)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
