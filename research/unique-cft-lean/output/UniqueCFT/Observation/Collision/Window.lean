module

public import UniqueCFT.Observation.Collision.Power
public import UniqueCFT.Observation.Collision.Replica
public import UniqueCFT.Observation.Overlap.Collision
import Mathlib.Tactic.GCongr

/-!
# Weighted moment kernels on boxes of different sizes

The window measure may already exclude a conditioning box. One local
Gaussian square moment per window suffices. The additional observable may
depend on the exterior record and on any fixed coordinates, but does not
depend on the integration coordinates of the remaining labels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory ProbabilityTheory Mixture Overlap
open scoped RealInnerProductSpace

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [MeasurableSpace X]

/-- Local information about a window with length parameter `w`. The
replicas share the external report but are otherwise independent. -/
structure Window (ρ : Measure B) (p : B → Ω → ℝ) (ξ : Ω → X → ℝ)
    (γ c K : ℝ) (μ : Measure X) (w : ℝ) : Prop where
  pos : 0 < w
  integrable : ∀ s t, Integrable (fun y => ξ s y * ξ t y) μ
  moment : SignedMoment (replicaLaw ρ p p)
    (fun z => dose γ c w * windowProduct μ ξ z.2.1 z.2.2) K

variable {ρ : Measure B} [IsProbabilityMeasure ρ] {p A : B → Ω → ℝ}
    {ξ : Ω → X → ℝ} {γ c K a : ℝ}
    (mp : ∀ s, Measurable (fun b => p b s))
    (hp : ∀ b s, 0 ≤ p b s) (hp1 : ∀ b, ∑ s, p b s = 1)

include mp hp hp1

/-- Realize the weighted overlap by the Gram matrix of a finite Gaussian
experiment. The experiment is allowed to depend on the chosen window. -/
theorem Window.of_density {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {S : Ω → E}
    {μ : Measure X} {u : ℝ} (hu : 0 < u)
    (hξ : ∀ s t, Integrable (fun y => ξ s y * ξ t y) μ)
    (hinner : ∀ s t, ⟪S s, S t⟫ = dose γ c u * windowProduct μ ξ s t)
    (hm : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) 2 K) :
    Window ρ p ξ γ c K μ u := by
  refine ⟨hu, hξ, ?_⟩
  simpa only [hinner] using signedMoment_of_density mp hp hp1 hm

variable {m : ℕ} {μ : Fin m → Measure X} [∀ i, SigmaFinite (μ i)]
    {w : Fin m → ℝ}

omit mp [MeasurableSpace Ω] [MeasurableSingletonClass Ω] in
private theorem empty_weightedMoment_le (hA : ∀ b s, |A b s| ≤ a)
    (hm : m = 0) :
    (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi μ ∂ρ) ≤ a ^ 2 := by
  subst m
  have hb (b : B) : |∑ s, p b s * A b s| ≤ a := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ s, p b s * a := Finset.sum_le_sum fun s _ => by
        rw [abs_mul, abs_of_nonneg (hp b s)]
        exact mul_le_mul_of_nonneg_left (hA b s) (hp b s)
      _ = a := by rw [← Finset.sum_mul, hp1, one_mul]
  have he : (Measure.pi μ).real Set.univ = 1 := by
    rw [Measure.real, Measure.pi_univ]
    simp
  simp only [weightedMoment, Finset.univ_eq_empty, Finset.prod_empty, mul_one,
    integral_const, he, one_smul]
  calc
    _ ≤ ∫ _ : B, a ^ 2 ∂ρ := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
        (integrable_const _)
      exact Filter.Eventually.of_forall fun b =>
        sq_le_sq.mpr ((hb b).trans (le_abs_self _))
    _ = _ := by simp

/-- Local weighted kernel estimate with one gain per integrated label. -/
theorem weightedMoment_bound (mA : ∀ s, Measurable (fun b => A b s))
    (hA : ∀ b s, |A b s| ≤ a) (ha : 0 ≤ a) (hc : 0 < c) (hK : 1 ≤ K)
    (hw : ∀ i, Window ρ p ξ γ c K (μ i) (w i)) :
    Integrable (fun b => ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi μ) ρ ∧
    Real.sqrt (∫ b, ∫ x, weightedMoment (p b) (A b) ξ x ^ 2 ∂Measure.pi μ ∂ρ) ≤
      labelConstant K c ^ m * Real.sqrt (m.factorial : ℝ) * a * ∏ i, w i ^ kappa γ := by
  obtain ⟨hi, h⟩ := collision_estimate (ρ := ρ) (κ := μ) (ξ := ξ) (p := p)
    (c := fun i => dose γ c (w i)) mp hp hp1 mA hA (fun i => (hw i).integrable)
    (fun i => dose_pos hc (hw i).pos) hK (fun i => (hw i).moment.pos.2)
    (fun i => (hw i).moment.neg.2)
  exact ⟨hi, sqrt_overlap_bound hK hc ha (fun i => (hw i).pos)
    (empty_weightedMoment_le hp hp1 hA) (fun _ => h)⟩

/-- The unweighted moment estimate in one common window. -/
theorem moment_bound {ν : Measure X} [SigmaFinite ν] {l : ℝ}
    (hc : 0 < c) (hK : 1 ≤ K) (hw : Window ρ p ξ γ c K ν l) (n : ℕ) :
    Real.sqrt (∫ b, ∫ x, weightedMoment (p b) (fun _ => 1) ξ x ^ 2
      ∂Measure.pi (fun _ : Fin n => ν) ∂ρ) ≤
      labelConstant K c ^ n * Real.sqrt (n.factorial : ℝ) * l ^ (kappa γ * n) := by
  simpa only [mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Real.rpow_mul_natCast hw.pos.le] using
    (weightedMoment_bound (m := n) (μ := fun _ => ν) (w := fun _ => l)
      (A := fun _ _ => 1) mp hp hp1 (fun _ => measurable_const)
      (fun _ _ => le_of_eq abs_one) zero_le_one hc hK (fun _ => hw)).2

end UniqueCFT.Observation.Collision
end
