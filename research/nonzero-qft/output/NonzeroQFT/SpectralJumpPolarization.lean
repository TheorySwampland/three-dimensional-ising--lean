module

public import NonzeroQFT.SpectralBranch
public import NonzeroQFT.SpectralJumpDisk
import Mathlib.Analysis.Analytic.Constructions

/-!
# Positive polarizations of reflected spectral branches

The left reflection in the forward term is removed by applying the row
involution before taking the quadratic form. The reflected term then retains
the involution on both matrix labels. The positive Laplace measure of the
quadratic form replaces the forward Cauchy sum on the real trace.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NonzeroQFT

/-- Quadratic form associated with a finite matrix of scalar entries. -/
def spectralPolarization {ι : Type*} [Fintype ι]
    (d : ι → ℂ) (M : ι → ι → ℂ) : ℂ :=
  ∑ i, ∑ j, (star (d i) * d j) * M i j

private theorem spectralPolarization_add {ι : Type*} [Fintype ι]
    (d : ι → ℂ) (M N : ι → ι → ℂ) :
    spectralPolarization d (fun i j => M i j + N i j) =
      spectralPolarization d M + spectralPolarization d N := by
  simp only [spectralPolarization, mul_add, Finset.sum_add_distrib]

private theorem spectralPolarization_mul {ι : Type*} [Fintype ι]
    (d : ι → ℂ) (a : ℂ) (M : ι → ι → ℂ) :
    spectralPolarization d (fun i j => a * M i j) = a * spectralPolarization d M := by
  simp only [spectralPolarization, Finset.mul_sum, mul_left_comm]

/-- Entrywise holomorphy passes to a finite quadratic form. -/
theorem differentiableOn_spectralPolarization {ι X : Type*}
    [Fintype ι] [NormedAddCommGroup X] [NormedSpace ℂ X]
    {T : X → ι → ι → ℂ} {U : Set X} (d : ι → ℂ)
    (hT : ∀ i j, DifferentiableOn ℂ (fun q => T q i j) U) :
    DifferentiableOn ℂ (fun q => spectralPolarization d (T q)) U := by
  unfold spectralPolarization
  apply DifferentiableOn.fun_sum
  intro i _
  apply DifferentiableOn.fun_sum
  intro j _
  exact DifferentiableOn.mul (differentiableOn_const _) (hT i j)

private theorem spectralPolarization_cauchy_eq_of_laplace {ι κ : Type*}
    [Fintype ι] [Fintype κ] (d : ι → ℂ) (c : κ → ℂ)
    (μ : ι → ι → κ → FiniteMeasure ℝ) (ρ : FiniteMeasure ℝ)
    {m : ℝ} (hm : 0 < m) (hμ : ∀ i j k, ∀ᵐ E ∂(μ i j k).toMeasure, m ≤ E)
    (hρ : ∀ᵐ E ∂ρ.toMeasure, m ≤ E)
    (hLaplace : ∀ t : ℝ, 0 ≤ t →
      spectralPolarization d (fun i j => ∑ k, c k * spectralBranchLaplace (μ i j k) t) =
        spectralBranchLaplace ρ t) (q : ℝ) :
    spectralPolarization d (fun i j => spectralBranchCauchy c (μ i j) q) =
      spectralCauchyTransform ρ.toMeasure q := by
  let c' (r : ι × ι × κ) := (star (d r.1) * d r.2.1) * c r.2.2
  let μ' (r : ι × ι × κ) := μ r.1 r.2.1 r.2.2
  have hsum (f : FiniteMeasure ℝ → ℂ) :
      (∑ r, c' r * f (μ' r)) =
        spectralPolarization d (fun i j => ∑ k, c k * f (μ i j k)) := by
    simp only [c', μ', spectralPolarization, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]
  have hInt := integral_fourierLaplace_sum c' μ' hm
    (fun r => hμ r.1 r.2.1 r.2.2) q
  rw [hsum (fun ν => spectralCauchyTransform ν.toMeasure q)] at hInt
  unfold spectralBranchCauchy
  rw [← hInt, ← integral_fourierLaplace_eq_spectralCauchyTransform ρ hm hρ q]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  dsimp only
  rw [hsum (fun ν => spectralBranchLaplace ν t), hLaplace t (mem_Ioi.mp ht).le]

private theorem differentiableOn_reflected_spectralBranchCauchy {κ : Type*} [Fintype κ]
    (c : κ → ℂ) (μ : κ → FiniteMeasure ℝ) (hμ : ∀ k, (μ k).toMeasure.support ⊆ Ici 0) :
    DifferentiableOn ℂ (fun q => spectralBranchCauchy c μ (-q)) {q | 0 < q.im} := by
  unfold spectralBranchCauchy
  apply DifferentiableOn.fun_sum
  intro k _
  exact DifferentiableOn.mul (differentiableOn_const _)
    (spectralCauchyTransform_neg_analyticOn_upperHalfPlane (hμ k)).differentiableOn

/-- The real Fourier trace of entrywise wedge continuations excludes subthreshold
energy in each positive polarization of the forward spectral fiber. The
polarization measure is identified by its Laplace representation in the time
variable. -/
theorem support_Ici_of_spectralBranch_polarization_wedge {ι κ : Type*}
    [Fintype ι] [Fintype κ] {A m p : ℝ} (hA : 0 ≤ A) (hm : 0 < m) (hp : 0 < p)
    {σ : ι → ι} (hσ : Function.Involutive σ)
    {h : ℝ → ι → ι → ℂ} {c : κ → ℂ} {μ : ι → ι → κ → FiniteMeasure ℝ}
    (hμ : ∀ i j k, ∀ᵐ E ∂(μ i j k).toMeasure, m ≤ E)
    (hreflect : ∀ t i j, h (-t) i j = h t (σ i) (σ j))
    (hLaplace : ∀ (t : ℝ), 0 ≤ t → ∀ i j,
      h (A + t) i j = ∑ k, c k * spectralBranchLaplace (μ (σ i) j k) t)
    (hint : ∀ i j, Integrable (fun t => h t i j) volume)
    {F : (ℂ × ℂ) → ι → ι → ℂ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun q => F q i j) spectralFrequencyWedge)
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 → ∀ i j,
      F (spectralDiagonalPair p (t : ℂ)) i j = spectralBranchFourier h t i j)
    (d : ι → ℂ) {ρ : FiniteMeasure ℝ} (hρ : ∀ᵐ E ∂ρ.toMeasure, m ≤ E)
    (hdiag : ∀ t : ℝ, 0 ≤ t →
      spectralPolarization d (fun i j => h (A + t) (σ i) j) =
        spectralBranchLaplace ρ t) :
    ρ.toMeasure.support ⊆ Ici p := by
  let F' (q : ℂ) := spectralPolarization d (fun i j => F (spectralDiagonalPair p q) (σ i) j)
  let C (q : ℂ) := spectralPolarization d
    (fun i j => spectralBranchCenter A (fun t => h t (σ i) j) q)
  let N (q : ℂ) := spectralPolarization d (fun i j =>
    spectralBranchCauchy c (μ (σ i) (σ j)) (-q))
  let w (q : ℂ) := spectralBranchPhase q A
  let w' (q : ℂ) := spectralBranchPhase (-q) A
  let W (q : ℂ) := C q + w' q * N q
  let G (q : ℂ) := W q + w q * spectralCauchyTransform ρ.toMeasure q
  have hF' : DifferentiableOn ℂ F' (Metric.ball 0 p) :=
    differentiableOn_spectralPolarization d
      (fun i j => differentiableOn_spectralDiagonalPair (hF (σ i) j) hp)
  have hC : DifferentiableOn ℂ C univ :=
    differentiableOn_spectralPolarization d (fun i j =>
      (differentiable_spectralBranchCenter hA (hint (σ i) j).integrableOn).differentiableOn)
  have hw : Differentiable ℂ w := by
    exact differentiable_spectralBranchPhase A
  have hw' : Differentiable ℂ w' := by
    exact (differentiable_spectralBranchPhase A).comp differentiable_neg
  have hN : DifferentiableOn ℂ N {q | q.re ≠ 0} := by
    apply differentiableOn_spectralPolarization d
    intro i j
    exact (differentiableOn_spectralBranchCauchy c _).comp differentiableOn_id.neg
      (fun q hq => by simpa using hq)
  have hG : DifferentiableOn ℂ G {q | q.re ≠ 0} :=
    ((hC.mono (subset_univ _)).add (hw'.differentiableOn.mul hN)).add
      (hw.differentiableOn.mul spectralCauchyTransform_analyticOn_offAxis.differentiableOn)
  have hN' : DifferentiableOn ℂ N {q | 0 < q.im} := by
    apply differentiableOn_spectralPolarization d
    intro i j
    apply differentiableOn_reflected_spectralBranchCauchy
    intro k
    apply Measure.support_subset_of_isClosed isClosed_Ici
    filter_upwards [hμ (σ i) (σ j) k] with E hE
    exact hm.le.trans hE
  have hW : DifferentiableOn ℂ W {q | 0 < q.im} :=
    (hC.mono (subset_univ _)).add (hw'.differentiableOn.mul hN')
  have hreal (t : ℝ) (ht : |t| < p) (ht0 : t ≠ 0) : F' t = G t := by
    have htrace' (i j : ι) : F (spectralDiagonalPair p (t : ℂ)) (σ i) j =
        spectralBranch A σ h c μ t (σ i) j := by
      rw [htrace t ht ht0, spectralBranch_eq_fourier hA hσ hm hμ hreflect hLaplace]
      have hpcont : Continuous (spectralBranchPhase (t : ℂ)) := by
        unfold spectralBranchPhase
        fun_prop
      exact (hint (σ i) j).bdd_mul (c := 1) hpcont.aestronglyMeasurable (ae_of_all _ fun x => by
        rw [norm_spectralBranchPhase]
        simp)
    have hC' := spectralPolarization_cauchy_eq_of_laplace d c μ ρ hm hμ hρ
      (fun t ht => by simpa only [hLaplace t ht, hσ _] using hdiag t ht) t
    unfold F' G W
    simp_rw [htrace', spectralBranch, hσ _]
    rw [spectralPolarization_add, spectralPolarization_add,
      spectralPolarization_mul, spectralPolarization_mul, hC']
    change C t + w t * spectralCauchyTransform ρ.toMeasure t + w' t * N t =
      C t + w' t * N t + w t * spectralCauchyTransform ρ.toMeasure t
    ac_rfl
  exact support_Ici_of_weighted_spectralCauchy_disk hm
    (Measure.support_subset_of_isClosed isClosed_Ici hρ) hF' hG hreal
    (hW.continuousOn.mono inter_subset_right) hw.continuous.continuousOn
    (fun q _ => Complex.exp_ne_zero _) (fun _ _ => rfl)

end NonzeroQFT
