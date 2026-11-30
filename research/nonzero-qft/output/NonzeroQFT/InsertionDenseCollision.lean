module

public import NonzeroQFT.InsertionDenseCollisionWords
public import NonzeroQFT.InsertionDenseCollisionMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import NonzeroQFT.AngularDensityUniqueness

/-! Control of the polynomial OS norm using the positive joint measure. -/

@[expose] public section
noncomputable section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS

open MeasureTheory Filter OsterwalderSchraderAxiom
open scoped Topology InnerProductSpace ENNReal

variable {μ : FieldLaw} {m : FieldMirror} {n : ℕ}
  {M : MomentDistribution} {ρ : Measure (Config 2 (n + n))}

/-- Configurations whose two halves lie in the same set after reflecting the left half. -/
def densePairSet (m : FieldMirror) (K : Set (Config 2 n)) : Set (Config 2 (n + n)) :=
  {x | denseLeft m x ∈ K ∧ denseRight x ∈ K}

theorem isCompact_densePairSet (m : FieldMirror) {K : Set (Config 2 n)}
    (hK : IsCompact K) : IsCompact (densePairSet m K) := by
  let join : Config 2 n × Config 2 n → Config 2 (n + n) := fun y =>
    Fin.append (fun i => m.reflect.symm (y.1 i)) y.2
  have hc : Continuous join := by
    refine continuous_pi fun j => ?_
    induction j using Fin.addCases with
    | left j =>
      simpa only [join, Fin.append_left, Function.comp_def] using
        m.reflect.symm.continuous.comp ((continuous_apply j).comp continuous_fst)
    | right j =>
      simpa only [join, Fin.append_right, Function.comp_def] using
        (continuous_apply j).comp continuous_snd
  have he : densePairSet m K = join '' (K ×ˢ K) := by
    ext x
    constructor
    · intro hx
      refine ⟨(denseLeft m x, denseRight x), hx, ?_⟩
      funext j
      induction j using Fin.addCases with
      | left j => simp [join, denseLeft]
      | right j => simp only [join, Fin.append_right, denseRight]
    · rintro ⟨y, hy, rfl⟩
      change y.1 ∈ K ∧ y.2 ∈ K at hy
      have hl : denseLeft m (join y) = y.1 := by
        funext j
        simp [denseLeft, join]
      have hr : denseRight (join y) = y.2 := by
        funext j
        simp only [denseRight, join, Fin.append_right]
      simpa only [densePairSet, Set.mem_ofPred_eq, hl, hr] using hy
  rw [he]
  exact (hK.prod hK).image hc

private theorem denseCoefficient_pair_norm_le {ι : Type*} [Fintype ι]
    {f : ι → Fin n → Probe m} {c : ι → ℂ} {C : ℝ}
    (hC : 0 ≤ C) (hbound : ∀ x, ‖denseCoefficient f c x‖ ≤ C)
    (x : Config 2 (n + n)) :
    ‖star (denseCoefficient f c (denseLeft m x)) * denseCoefficient f c (denseRight x)‖ ≤
      C ^ 2 := by
  rw [norm_mul, norm_star, pow_two]
  exact mul_le_mul (hbound _) (hbound _) (norm_nonneg _) hC

/-- The square of the OS norm is bounded by the squared coefficient bound times
the joint mass of any finite-mass region supporting the reflected product. -/
theorem norm_denseVector_sq_le_of_pair_support (D : Datum μ m)
    (hρ : RepresentsJointMeasure M (n + n) ρ) (hM : RepresentsFieldMoments μ M)
    {ι : Type*} [Fintype ι] (f : ι → Fin n → Probe m) (c : ι → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ x, ‖denseCoefficient f c x‖ ≤ C)
    {S : Set (Config 2 (n + n))} (hS : ρ S < ∞)
    (hsupport : ∀ x, x ∉ S →
      star (denseCoefficient f c (denseLeft m x)) * denseCoefficient f c (denseRight x) = 0) :
    ‖denseVector D f c‖ ^ 2 ≤ C ^ 2 * ρ.real S := by
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_denseVector_eq_integral D hρ hM]
  apply (Complex.re_le_norm _).trans
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupport]
  exact norm_setIntegral_le_of_norm_le_const_ae hS <|
    ae_of_all _ (denseCoefficient_pair_norm_le hC hbound)

private theorem denseCoefficient_pair_eq_zero {ι : Type*} [Fintype ι]
    {f : ι → Fin n → Probe m} {c : ι → ℂ} {K : Set (Config 2 n)}
    (hsupport : ∀ x, x ∉ K → denseCoefficient f c x = 0)
    (x : Config 2 (n + n)) (hx : x ∉ densePairSet m K) :
    star (denseCoefficient f c (denseLeft m x)) * denseCoefficient f c (denseRight x) = 0 := by
  by_cases hl : denseLeft m x ∈ K
  · have hr : denseRight x ∉ K := fun hr => hx ⟨hl, hr⟩
    rw [hsupport _ hr, mul_zero]
  · rw [hsupport _ hl, star_zero, zero_mul]

/-- Uniform coefficient control on a fixed compact set bounds the OS norm. -/
theorem norm_denseVector_sq_le (D : Datum μ m) (hρ : RepresentsJointMeasure M (n + n) ρ)
    (hM : RepresentsFieldMoments μ M) {ι : Type*} [Fintype ι]
    (f : ι → Fin n → Probe m) (c : ι → ℂ) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ x, ‖denseCoefficient f c x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hsupport : ∀ x, x ∉ K → denseCoefficient f c x = 0) :
    ‖denseVector D f c‖ ^ 2 ≤ C ^ 2 * ρ.real (densePairSet m K) := by
  let : ρ.Regular := hρ.1
  exact norm_denseVector_sq_le_of_pair_support D hρ hM f c hC hbound
    (isCompact_densePairSet m hK).measure_lt_top (denseCoefficient_pair_eq_zero hsupport)

/-- Uniformly bounded coefficients on one compact set converge to zero in OS
norm when they converge pointwise to zero on every configuration of distinct points. -/
theorem tendsto_denseVector_zero_of_offCoincidence (D : Datum μ m)
    (hρ : RepresentsJointMeasure M (n + n) ρ) (hM : RepresentsFieldMoments μ M)
    (hnull : ρ (coincidenceLocus 2 (n + n)) = 0)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (f : (j : ℕ) → ι j → Fin n → Probe m) (c : (j : ℕ) → ι j → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ j x, ‖denseCoefficient (f j) (c j) x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hsupport : ∀ j x, x ∉ K → denseCoefficient (f j) (c j) x = 0)
    (hpoint : ∀ x, Function.Injective x →
      Tendsto (fun j => denseCoefficient (f j) (c j) x) atTop (𝓝 0)) :
    Tendsto (fun j => denseVector D (f j) (c j)) atTop (𝓝 0) := by
  let : ρ.Regular := hρ.1
  let S := densePairSet m K
  let : IsFiniteMeasure (ρ.restrict S) :=
    isFiniteMeasure_restrict.mpr (isCompact_densePairSet m hK).measure_lt_top.ne
  let F (j : ℕ) (x : Config 2 (n + n)) :=
    star (denseCoefficient (f j) (c j) (denseLeft m x)) *
      denseCoefficient (f j) (c j) (denseRight x)
  have hdistinct : ∀ᵐ x ∂ρ, Function.Injective x := by
    rw [ae_iff]
    have he : {x : Config 2 (n + n) | ¬ Function.Injective x} =
        coincidenceLocus 2 (n + n) := by
      rw [← Set.compl_ofPred, setOf_injective_config_eq_compl_coincidenceLocus, compl_compl]
    rwa [he]
  have hint : Tendsto (fun j => ∫ x in S, F j x ∂ρ) atTop (𝓝 0) := by
    simpa only [integral_zero] using
      (tendsto_integral_of_dominated_convergence
        (μ := ρ.restrict S) (F := F) (f := fun _ => 0) (fun _ => C ^ 2)
        (fun j => ((integrable_denseCoefficient_pair ρ (f j) (c j) (f j) (c j)).restrict
          (s := S)).aestronglyMeasurable)
        (integrable_const _)
        (fun j => ae_of_all _ (denseCoefficient_pair_norm_le hC (hbound j)))
        ((ae_restrict_of_ae hdistinct).mono fun x hx => by
          have hl : Function.Injective (denseLeft m x) :=
            m.reflect.injective.comp (hx.comp (Fin.castAdd_injective n n))
          have hr : Function.Injective (denseRight x) := hx.comp (Fin.natAdd_injective n n)
          simpa only [F, star_zero, zero_mul] using
            ((hpoint _ hl).star.mul (hpoint _ hr))))
  have hinner (j : ℕ) : ‖denseVector D (f j) (c j)‖ ^ 2 =
      (∫ x in S, F j x ∂ρ).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_denseVector_eq_integral D hρ hM]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero
      (denseCoefficient_pair_eq_zero (hsupport j))]
    rfl
  have hsquare : Tendsto (fun j => ‖denseVector D (f j) (c j)‖ ^ 2) atTop (𝓝 0) := by
    simpa only [hinner, Function.comp_def, Complex.zero_re] using
      (Complex.continuous_re.tendsto _).comp hint
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsquare

/-- If the right coefficient vanishes outside shrinking neighborhoods of one
diagonal, the corresponding finite vectors tend to zero in the OS space. -/
theorem tendsto_denseVector_zero_of_collisionStrip (D : Datum μ m)
    (hρ : RepresentsJointMeasure M (n + n) ρ) (hM : RepresentsFieldMoments μ M)
    (hnull : ρ (coincidenceLocus 2 (n + n)) = 0)
    {ι : ℕ → Type*} [∀ j, Fintype (ι j)]
    (f : (j : ℕ) → ι j → Fin n → Probe m) (c : (j : ℕ) → ι j → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hbound : ∀ j x, ‖denseCoefficient (f j) (c j) x‖ ≤ C)
    {K : Set (Config 2 n)} (hK : IsCompact K)
    (hsupport : ∀ j x, x ∉ K → denseCoefficient (f j) (c j) x = 0)
    {a b : Fin n} (hab : a ≠ b) {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0))
    (hstrip : ∀ j x, r j < dist (x a) (x b) → denseCoefficient (f j) (c j) x = 0) :
    Tendsto (fun j => denseVector D (f j) (c j)) atTop (𝓝 0) := by
  let : ρ.Regular := hρ.1
  let S := densePairSet m K
  have hS : IsCompact S := isCompact_densePairSet m hK
  have hne : a.natAdd n ≠ b.natAdd n := fun h => hab (Fin.natAdd_injective n n h)
  let T (j : ℕ) := collisionStrip S (a.natAdd n) (b.natAdd n) (r j)
  have hmass : Tendsto (fun j => ρ.real (T j)) atTop (𝓝 0) :=
    (tendsto_measure_collisionStrip_real hS hnull hne).comp hr
  have hsq (j : ℕ) : ‖denseVector D (f j) (c j)‖ ^ 2 ≤ C ^ 2 * ρ.real (T j) := by
    have hTS : T j ⊆ S := Set.inter_subset_left
    refine norm_denseVector_sq_le_of_pair_support D hρ hM (f j) (c j) hC (hbound j)
      ((measure_mono hTS).trans_lt hS.measure_lt_top) fun x hx => ?_
    by_cases hxS : x ∈ S
    · have hdist : r j < dist (denseRight x a) (denseRight x b) :=
        lt_of_not_ge fun hd => hx ⟨hxS, hd⟩
      rw [hstrip j _ hdist, mul_zero]
    · exact denseCoefficient_pair_eq_zero (hsupport j) x hxS
  have hlim : Tendsto (fun j => ‖denseVector D (f j) (c j)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hsq (by simpa only [mul_zero] using hmass.const_mul (C ^ 2))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Function.comp_def, Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hlim

end ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS
