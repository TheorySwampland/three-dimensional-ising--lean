module

public import NonzeroQFT.SpectralBranchCenter
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Delayed spectral branches

The complex formula in rotation-audit equation (A8) represents the ordinary real-time
Fourier integral. The reflection acts on the row index of the positive-time tail
and on the column index of the negative-time tail.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NonzeroQFT

/-- The ordinary Fourier transform of a time slice, entry by entry. -/
def spectralBranchFourier {ι : Type*} (h : ℝ → ι → ι → ℂ) (q : ℝ) (i j : ι) : ℂ :=
  ∫ t : ℝ, spectralBranchPhase q t * h t i j

/-- The Cauchy transform of a finite complex combination of positive measures,
as obtained by polarizing the positive Laplace representations. -/
def spectralBranchCauchy {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (μ : κ → FiniteMeasure ℝ) (q : ℂ) : ℂ :=
  ∑ k, c k * spectralCauchyTransform (μ k).toMeasure q

/-- The two half-plane branches share one formula with separately permuted tails. -/
def spectralBranch {ι κ : Type*} [Fintype κ] (A : ℝ) (σ : ι → ι)
    (h : ℝ → ι → ι → ℂ) (c : κ → ℂ) (μ : ι → ι → κ → FiniteMeasure ℝ)
    (q : ℂ) (i j : ι) : ℂ :=
  spectralBranchCenter A (fun t => h t i j) q +
    spectralBranchPhase q A * spectralBranchCauchy c (μ (σ i) j) q +
    spectralBranchPhase (-q) A * spectralBranchCauchy c (μ i (σ j)) (-q)

private theorem integral_Ioi_translate (A : ℝ) (f : ℝ → ℂ) :
    (∫ t in Ioi A, f t) = ∫ t in Ioi (0 : ℝ), f (t + A) := by
  have hemb : MeasurableEmbedding fun t : ℝ => t + A :=
    (Homeomorph.addRight A).isClosedEmbedding.measurableEmbedding
  have hpre : (fun t : ℝ => t + A) ⁻¹' Ioi A = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro ht <;> linarith
  simpa only [map_add_right_eq_self, hpre] using
    hemb.setIntegral_map (μ := volume) f (Ioi A)

private theorem spectralBranchPhase_add (q : ℂ) (a t : ℝ) :
    spectralBranchPhase q (t + a) = spectralBranchPhase q a * spectralBranchPhase q t := by
  simp only [spectralBranchPhase, ← Complex.exp_add, Complex.ofReal_add]
  congr 1
  ring

private theorem spectralBranchPhase_neg (q : ℂ) (t : ℝ) :
    spectralBranchPhase q (-t) = spectralBranchPhase (-q) t := by
  simp [spectralBranchPhase]

/-- A delayed positive-time Laplace representation gives the corresponding phase-weighted tail. -/
theorem integral_delayedLaplace {κ : Type*} [Fintype κ]
    (A : ℝ) (h : ℝ → ℂ) (c : κ → ℂ) (μ : κ → FiniteMeasure ℝ)
    {m : ℝ} (hm : 0 < m) (hμ : ∀ k, ∀ᵐ E ∂(μ k).toMeasure, m ≤ E)
    (hLaplace : ∀ t : ℝ, 0 ≤ t →
      h (A + t) = ∑ k, c k * spectralBranchLaplace (μ k) t) (q : ℝ) :
    (∫ t in Ioi A, spectralBranchPhase q t * h t) =
      spectralBranchPhase q A * spectralBranchCauchy c μ q := by
  rw [integral_Ioi_translate, spectralBranchCauchy, ← integral_fourierLaplace_sum c μ hm hμ q,
    ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [spectralBranchPhase_add, add_comm t A, hLaplace t (mem_Ioi.mp ht).le, mul_assoc]

/-- A8 on the real axis, with independent row and column reflection actions. -/
theorem spectralBranch_eq_fourier {ι κ : Type*} [Fintype κ]
    {A : ℝ} (hA : 0 ≤ A) {σ : ι → ι} (hσ : Function.Involutive σ)
    {h : ℝ → ι → ι → ℂ} {c : κ → ℂ} {μ : ι → ι → κ → FiniteMeasure ℝ}
    {m : ℝ} (hm : 0 < m) (hμ : ∀ i j k, ∀ᵐ E ∂(μ i j k).toMeasure, m ≤ E)
    (hreflect : ∀ t i j, h (-t) i j = h t (σ i) (σ j))
    (hLaplace : ∀ (t : ℝ), 0 ≤ t → ∀ i j,
      h (A + t) i j = ∑ k, c k * spectralBranchLaplace (μ (σ i) j k) t)
    (q : ℝ) (i j : ι)
    (hint : Integrable (fun t => spectralBranchPhase q t * h t i j) volume) :
    spectralBranch A σ h c μ q i j = spectralBranchFourier h q i j := by
  let f (t : ℝ) := spectralBranchPhase q t * h t i j
  have hright := integral_delayedLaplace A (fun t => h t i j) c (μ (σ i) j)
    hm (hμ _ _) (fun t ht => hLaplace t ht i j) q
  have hleft : (∫ t in Iic (-A), f t) =
      spectralBranchPhase (-(q : ℂ)) A * spectralBranchCauchy c (μ i (σ j)) (-(q : ℂ)) := by
    rw [← integral_comp_neg_Ioi A f]
    have hneg : (fun t => f (-t)) = fun t => spectralBranchPhase (-q : ℝ) t * h t (σ i) (σ j) := by
      funext t
      simp only [f, hreflect, spectralBranchPhase_neg, Complex.ofReal_neg]
    simp_rw [hneg]
    simpa only [Complex.ofReal_neg] using integral_delayedLaplace A
      (fun t => h t (σ i) (σ j)) c (μ i (σ j)) hm (hμ _ _)
      (fun t ht => by simpa only [hσ i] using hLaplace t ht (σ i) (σ j)) (-q)
  have hsplit : (∫ t in Iic A, f t) = (∫ t in Iic (-A), f t) + ∫ t in Icc (-A) A, f t := by
    rw [integral_Icc_eq_integral_Ioc, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hint.integrableOn hint.integrableOn, Iic_union_Ioc_eq_Iic (by linarith)]
  rw [spectralBranchFourier, ← intervalIntegral.integral_Iic_add_Ioi (b := A)
    hint.integrableOn hint.integrableOn]
  change _ = (∫ t in Iic A, f t) + ∫ t in Ioi A, f t
  rw [hsplit, hleft, hright, spectralBranch, spectralBranchCenter]
  abel

theorem differentiable_spectralBranchPhase (t : ℝ) :
    Differentiable ℂ (fun q => spectralBranchPhase q t) := by
  unfold spectralBranchPhase
  fun_prop

theorem differentiableOn_spectralBranchCauchy {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (μ : κ → FiniteMeasure ℝ) :
    DifferentiableOn ℂ (spectralBranchCauchy c μ) {q : ℂ | q.re ≠ 0} := by
  unfold spectralBranchCauchy
  apply DifferentiableOn.fun_sum
  intro k _
  exact DifferentiableOn.mul (differentiableOn_const (c k))
    spectralCauchyTransform_analyticOn_offAxis.differentiableOn

/-- The branches are holomorphic in each open half-plane. -/
theorem differentiableOn_spectralBranch {ι κ : Type*} [Fintype κ]
    {A : ℝ} (hA : 0 ≤ A) (σ : ι → ι)
    {h : ℝ → ι → ι → ℂ} (c : κ → ℂ) (μ : ι → ι → κ → FiniteMeasure ℝ)
    (i j : ι) (hint : IntegrableOn (fun t => h t i j) (Icc (-A) A)) :
    DifferentiableOn ℂ (fun q => spectralBranch A σ h c μ q i j) {q : ℂ | q.re ≠ 0} := by
  have hneg : MapsTo (fun q : ℂ => -q) {q : ℂ | q.re ≠ 0} {q : ℂ | q.re ≠ 0} :=
    fun _ hq => by simpa using hq
  unfold spectralBranch
  refine ((differentiable_spectralBranchCenter hA hint).differentiableOn.add
    ((differentiable_spectralBranchPhase A).differentiableOn.mul
      (differentiableOn_spectralBranchCauchy c _))).add ?_
  exact ((differentiable_spectralBranchPhase A).differentiableOn.comp
    differentiableOn_id.neg hneg).mul
    ((differentiableOn_spectralBranchCauchy c _).comp differentiableOn_id.neg hneg)

theorem analyticOnNhd_spectralBranch {ι κ : Type*} [Fintype κ]
    {A : ℝ} (hA : 0 ≤ A) (σ : ι → ι)
    {h : ℝ → ι → ι → ℂ} (c : κ → ℂ) (μ : ι → ι → κ → FiniteMeasure ℝ)
    (i j : ι) (hint : IntegrableOn (fun t => h t i j) (Icc (-A) A)) :
    AnalyticOnNhd ℂ (fun q => spectralBranch A σ h c μ q i j) {q : ℂ | q.re ≠ 0} :=
  (differentiableOn_spectralBranch hA σ c μ i j hint).analyticOnNhd
    (isOpen_ne_fun Complex.continuous_re continuous_const)

/-- Weighted mass controlling a finite complex combination of positive measures. -/
def spectralBranchMass {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (μ : κ → FiniteMeasure ℝ) : ℝ :=
  ∑ k, ‖c k‖ * (μ k).toMeasure.real univ

theorem norm_spectralBranchCauchy_le {κ : Type*} [Fintype κ] (c : κ → ℂ)
    (μ : κ → FiniteMeasure ℝ) (q : ℂ) (hq : q.re ≠ 0) :
    ‖spectralBranchCauchy c μ q‖ ≤ spectralBranchMass c μ * |q.re|⁻¹ := by
  have hkernel (E : ℝ) : ‖((E : ℂ) + Complex.I * q)⁻¹‖ ≤ |q.re|⁻¹ := by
    rw [norm_inv]
    apply inv_anti₀
    · exact abs_pos.mpr hq
    · simpa [Complex.add_im, Complex.mul_im] using
        Complex.abs_im_le_norm ((E : ℂ) + Complex.I * q)
  calc
    _ ≤ ∑ k, ‖c k * spectralCauchyTransform (μ k).toMeasure q‖ := norm_sum_le _ _
    _ ≤ ∑ k, ‖c k‖ * (|q.re|⁻¹ * (μ k).toMeasure.real univ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact norm_integral_le_of_norm_le_const (ae_of_all _ hkernel)
    _ = _ := by
      rw [spectralBranchMass, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by ring

/-- A9 on both open half-planes. The same constants work for every transverse momentum
whose time slices and polarized masses obey the supplied uniform bounds. -/
theorem norm_spectralBranch_le {ι κ : Type*} [Fintype κ]
    {A K M : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K) (hM : 0 ≤ M) (σ : ι → ι)
    {h : ℝ → ι → ι → ℂ} (c : κ → ℂ) (μ : ι → ι → κ → FiniteMeasure ℝ)
    (i j : ι) (hh : ∀ t ∈ Icc (-A) A, ‖h t i j‖ ≤ K)
    (hplus : spectralBranchMass c (μ (σ i) j) ≤ M)
    (hminus : spectralBranchMass c (μ i (σ j)) ≤ M)
    (q : ℂ) (hq : q.re ≠ 0) :
    ‖spectralBranch A σ h c μ q i j‖ ≤
      (2 * A * K + 2 * M) * Real.exp (A * |q.im|) * (1 + |q.re|⁻¹) := by
  let B := Real.exp (A * |q.im|)
  let r := |q.re|⁻¹
  have hB : 0 ≤ B := Real.exp_nonneg _
  have hr : 0 ≤ r := inv_nonneg.mpr (abs_nonneg _)
  have hphase (z : ℂ) : ‖spectralBranchPhase z A‖ ≤ Real.exp (A * |z.im|) := by
    rw [norm_spectralBranchPhase, Real.exp_le_exp, mul_comm z.im A]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hA
  have hplus' : ‖spectralBranchPhase q A * spectralBranchCauchy c (μ (σ i) j) q‖ ≤
      B * (M * r) := by
    rw [norm_mul]
    exact mul_le_mul (hphase q)
      ((norm_spectralBranchCauchy_le c _ q hq).trans (mul_le_mul_of_nonneg_right hplus hr))
      (norm_nonneg _) hB
  have hminus' : ‖spectralBranchPhase (-q) A * spectralBranchCauchy c (μ i (σ j)) (-q)‖ ≤
      B * (M * r) := by
    rw [norm_mul]
    refine mul_le_mul (by simpa [B] using hphase (-q)) ?_ (norm_nonneg _) hB
    have hq' : (-q).re ≠ 0 := by simpa using hq
    have hc : ‖spectralBranchCauchy c (μ i (σ j)) (-q)‖ ≤ spectralBranchMass c (μ i (σ j)) * r := by
      simpa [r] using norm_spectralBranchCauchy_le c (μ i (σ j)) (-q) hq'
    exact hc.trans (mul_le_mul_of_nonneg_right hminus hr)
  calc
    _ ≤ ((2 * A * K) * B + B * (M * r)) + B * (M * r) :=
      (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_spectralBranchCenter_le hA hh q) hplus')) hminus')
    _ ≤ _ := by
      change (2 * A * K) * B + B * (M * r) + B * (M * r) ≤
        (2 * A * K + 2 * M) * B * (1 + r)
      have hnonneg : 0 ≤ 2 * M * B + 2 * A * K * B * r := by positivity
      linarith

end NonzeroQFT
