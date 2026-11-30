module

public import NonzeroQFT.SpectralJumpPolarization
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Spectral gap from positive Laplace polarizations

The two scalar tails after row reflection have the measures of the original
and reflected coefficient vectors. Both are supplied by the positive kernel
representation.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped BigOperators

namespace NonzeroQFT

private theorem spectralPolarization_reflected_time {ι : Type*} [Fintype ι]
    {σ : ι → ι} (hσ : Function.Involutive σ) {h : ℝ → ι → ι → ℂ}
    (hreflect : ∀ t i j, h (-t) i j = h t (σ i) (σ j)) (d : ι → ℂ) (t : ℝ) :
    spectralPolarization d (fun i j => h (-t) (σ i) j) =
      spectralPolarization (d ∘ σ) (fun i j => h t (σ i) j) := by
  let e := Function.Involutive.toPerm σ hσ
  have heq := (e.prodCongr e).sum_comp (fun ij : ι × ι =>
    (star (d (σ ij.1)) * d (σ ij.2)) * h t (σ ij.1) ij.2)
  simpa [Fintype.sum_prod_type, e, Function.Involutive.toPerm, spectralPolarization,
    Function.comp_def, hreflect, hσ _] using heq

private theorem integrable_phase_mul (q : ℝ) {h : ℝ → ℂ}
    (hh : Integrable h volume) :
    Integrable (fun t => spectralBranchPhase (q : ℂ) t * h t) volume := by
  have hp : Continuous (spectralBranchPhase (q : ℂ)) := by
    unfold spectralBranchPhase
    fun_prop
  exact hh.bdd_mul (c := 1) hp.aestronglyMeasurable (ae_of_all _ fun t => by
    rw [norm_spectralBranchPhase]
    simp)

private theorem integral_delayedLaplace_single (A : ℝ) (h : ℝ → ℂ)
    (μ : FiniteMeasure ℝ) {m : ℝ} (hm : 0 < m) (hμ : ∀ᵐ E ∂μ.toMeasure, m ≤ E)
    (hLaplace : ∀ t : ℝ, 0 ≤ t → h (A + t) = spectralBranchLaplace μ t) (q : ℝ) :
    (∫ t in Ioi A, spectralBranchPhase q t * h t) =
      spectralBranchPhase q A * spectralCauchyTransform μ.toMeasure q := by
  simpa [spectralBranchCauchy] using integral_delayedLaplace A h
    (fun _ : Unit => (1 : ℂ)) (fun _ => μ) hm (fun _ => hμ)
    (fun t ht => by simpa using hLaplace t ht) q

private theorem scalar_branch_eq_fourier {A m : ℝ} (hA : 0 ≤ A) (hm : 0 < m)
    {h : ℝ → ℂ} (hh : Integrable h volume) {ρ ρ' : FiniteMeasure ℝ}
    (hρ : ∀ᵐ E ∂ρ.toMeasure, m ≤ E) (hρ' : ∀ᵐ E ∂ρ'.toMeasure, m ≤ E)
    (hpos : ∀ t : ℝ, 0 ≤ t → h (A + t) = spectralBranchLaplace ρ t)
    (hneg : ∀ t : ℝ, 0 ≤ t → h (-(A + t)) = spectralBranchLaplace ρ' t)
    (q : ℝ) :
    (∫ t, spectralBranchPhase q t * h t) = spectralBranchCenter A h q +
      spectralBranchPhase q A * spectralCauchyTransform ρ.toMeasure q +
      spectralBranchPhase (-(q : ℂ)) A * spectralCauchyTransform ρ'.toMeasure (-(q : ℂ)) := by
  let f (t : ℝ) := spectralBranchPhase q t * h t
  have hf := integrable_phase_mul q hh
  have hright := integral_delayedLaplace_single A h ρ hm hρ hpos q
  have hleft : (∫ t in Iic (-A), f t) =
      spectralBranchPhase (-(q : ℂ)) A * spectralCauchyTransform ρ'.toMeasure (-(q : ℂ)) := by
    rw [← integral_comp_neg_Ioi A f]
    have heq (t : ℝ) : f (-t) = spectralBranchPhase (-q : ℝ) t * h (-t) := by
      simp [f, spectralBranchPhase]
    simp_rw [heq]
    simpa only [Complex.ofReal_neg] using
      integral_delayedLaplace_single A (fun t => h (-t)) ρ' hm hρ' hneg (-q)
  have hsplit : (∫ t in Iic A, f t) =
      (∫ t in Iic (-A), f t) + ∫ t in Icc (-A) A, f t := by
    rw [integral_Icc_eq_integral_Ioc, ← setIntegral_union (Iic_disjoint_Ioc le_rfl)
      measurableSet_Ioc hf.integrableOn hf.integrableOn, Iic_union_Ioc_eq_Iic (by linarith)]
  change (∫ t, f t) = _
  rw [← intervalIntegral.integral_Iic_add_Ioi (b := A) hf.integrableOn hf.integrableOn,
    hsplit, hleft, hright, spectralBranchCenter]
  abel

/-- The two Laplace polarizations for `d` and `d ∘ σ` suffice for the spectral
support bound, when the entries have a common wedge continuation of their real
Fourier transforms. -/
theorem support_Ici_of_positive_polarization_wedge {ι : Type*} [Fintype ι]
    {A m p : ℝ} (hA : 0 ≤ A) (hm : 0 < m) (hp : 0 < p)
    {σ : ι → ι} (hσ : Function.Involutive σ)
    {h : ℝ → ι → ι → ℂ} (hreflect : ∀ t i j, h (-t) i j = h t (σ i) (σ j))
    (hint : ∀ i j, Integrable (fun t => h t i j) volume)
    {F : (ℂ × ℂ) → ι → ι → ℂ}
    (hF : ∀ i j, DifferentiableOn ℂ (fun q => F q i j) spectralFrequencyWedge)
    (htrace : ∀ t : ℝ, |t| < p → t ≠ 0 → ∀ i j,
      F (spectralDiagonalPair p (t : ℂ)) i j = spectralBranchFourier h t i j)
    (d : ι → ℂ) {ρ ρ' : FiniteMeasure ℝ}
    (hρ : ∀ᵐ E ∂ρ.toMeasure, m ≤ E)
    (hρ' : ∀ᵐ E ∂ρ'.toMeasure, m ≤ E)
    (hdiag : ∀ t : ℝ, 0 ≤ t →
      spectralPolarization d (fun i j => h (A + t) (σ i) j) = spectralBranchLaplace ρ t)
    (hdiag' : ∀ t : ℝ, 0 ≤ t →
      spectralPolarization (d ∘ σ) (fun i j => h (A + t) (σ i) j) = spectralBranchLaplace ρ' t) :
    ρ.toMeasure.support ⊆ Ici p := by
  let g (t : ℝ) := spectralPolarization d (fun i j => h t (σ i) j)
  let F' (z : ℂ × ℂ) := spectralPolarization d (fun i j => F z (σ i) j)
  have hF' := differentiableOn_spectralPolarization d (fun i j => hF (σ i) j)
  have hg : Integrable g volume := by
    unfold g spectralPolarization
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (hint (σ i) j).const_mul _
  have hneg (t : ℝ) (ht : 0 ≤ t) : g (-(A + t)) = spectralBranchLaplace ρ' t :=
    (spectralPolarization_reflected_time hσ hreflect d (A + t)).trans (hdiag' t ht)
  have hW : AnalyticOn ℂ (spectralBranchCenter A g) univ :=
    (((differentiable_spectralBranchCenter hA hg.integrableOn).differentiableOn
      (s := univ)).analyticOnNhd isOpen_univ).analyticOn
  refine support_Ici_of_delayed_spectralCauchy_wedge hp hm
    (Measure.support_subset_of_isClosed isClosed_Ici hρ)
    (Measure.support_subset_of_isClosed isClosed_Ici (hρ'.mono fun _ hE => hm.le.trans hE))
    (F := F') (W := spectralBranchCenter A g) (A := A) hF' hW ?_
  intro q hq hq0
  have hp_eq (q : ℂ) : spectralBranchPhase q A = Complex.exp (-(Complex.I * q * (A : ℂ))) := by
    unfold spectralBranchPhase
    congr 1
    ring
  rw [← hp_eq q, ← show spectralBranchPhase (-(q : ℂ)) A =
      Complex.exp (Complex.I * q * (A : ℂ)) from by
        rw [hp_eq]
        congr 1
        ring,
    ← scalar_branch_eq_fourier hA hm hg hρ hρ' hdiag hneg q]
  unfold F' g spectralPolarization
  simp_rw [htrace q hq hq0, spectralBranchFourier, Finset.mul_sum]
  have hterm (i j : ι) (t : ℝ) :
      spectralBranchPhase q t * ((star (d i) * d j) * h t (σ i) j) =
      (star (d i) * d j) * (spectralBranchPhase q t * h t (σ i) j) := by ring
  simp_rw [hterm]
  rw [integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
    · exact fun j _ => (integrable_phase_mul q (hint (σ i) j)).const_mul _
  · exact fun i _ => integrable_finsetSum _ (fun j _ =>
      (integrable_phase_mul q (hint (σ i) j)).const_mul _)

end NonzeroQFT
