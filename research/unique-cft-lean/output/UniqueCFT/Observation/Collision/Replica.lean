module

public import UniqueCFT.Observation.MixtureConditional
public import UniqueCFT.Observation.MixtureLaw
public import UniqueCFT.Observation.Entropy.Moment
import Mathlib.Tactic.Linarith

/-!
# Both signs of the conditional replica overlap

A single square moment of the likelihood controls both signs of the
overlap. The density for the reflected signal has the same square
integral, so the mixed term needs no additional estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory ProbabilityTheory Mixture
open scoped RealInnerProductSpace

/-- Two-sided exponential moments under a common law. -/
structure SignedMoment {Z : Type*} [MeasurableSpace Z]
    (μ : Measure Z) (u : Z → ℝ) (K : ℝ) : Prop where
  pos : Integrable (fun z => Real.exp (u z)) μ ∧ (∫ z, Real.exp (u z) ∂μ) ≤ K
  neg : Integrable (fun z => Real.exp (-(u z))) μ ∧ (∫ z, Real.exp (-(u z)) ∂μ) ≤ K

variable {B Ω E : Type*} [MeasurableSpace B]
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure B} [IsProbabilityMeasure ρ] {p : B → Ω → ℝ}
    (mp : ∀ i, Measurable fun x => p x i) (hp : ∀ x i, 0 ≤ p x i)
    (hp1 : ∀ x, ∑ i, p x i = 1)

include mp hp hp1

private theorem integrable_pair_test (f : Ω × Ω → ℝ) :
    Integrable (fun z => f z.2) (replicaLaw ρ p p) := by
  let := isProbabilityMeasure_replicaLaw ρ p p mp hp hp1 mp hp hp1
  have hi : Integrable f (Measure.map Prod.snd (replicaLaw ρ p p)) := Integrable.of_finite
  exact hi.comp_measurable measurable_snd

private theorem replica_eq_inner (S T : Ω → E) :
    (∫ z, Real.exp ⟪S z.2.1, T z.2.2⟫ ∂replicaLaw ρ p p) =
      ∫ z, conditionalDensity p S z * conditionalDensity p T z
        ∂ρ.prod (stdGaussian E) := by
  rw [integral_replicaLaw ρ p p mp hp mp hp _
    (integrable_pair_test mp hp hp1 (fun ij => Real.exp ⟪S ij.1, T ij.2⟫)),
    integral_conditionalDensity_mul ρ p p S T mp hp hp1 mp hp hp1]
  rfl

/-- A conditional likelihood square bound gives the two exponential
bounds for the replicas drawn after the same external report. -/
theorem signedMoment_of_density {S : Ω → E} {K : ℝ}
    (h : RpowBound (ρ.prod (stdGaussian E)) (conditionalDensity p S) 2 K) :
    SignedMoment (replicaLaw ρ p p) (fun z => ⟪S z.2.1, S z.2.2⟫) K := by
  let μ := ρ.prod (stdGaussian E)
  let f := conditionalDensity p S
  let g := conditionalDensity p (-S)
  have hf : Integrable (fun z => f z * f z) μ :=
    integrable_conditionalDensity_mul ρ p p S S mp hp hp1 mp hp hp1
  have hg : Integrable (fun z => g z * g z) μ :=
    integrable_conditionalDensity_mul ρ p p (-S) (-S) mp hp hp1 mp hp hp1
  have hfg : Integrable (fun z => f z * g z) μ :=
    integrable_conditionalDensity_mul ρ p p S (-S) mp hp hp1 mp hp hp1
  have hfK : (∫ z, f z * f z ∂μ) ≤ K := by
    simpa only [f, μ, Real.rpow_two, sq] using h.integral_le
  have heq : (∫ z, g z * g z ∂μ) = ∫ z, f z * f z ∂μ := by
    unfold f g μ
    rw [← replica_eq_inner mp hp hp1, ← replica_eq_inner mp hp hp1]
    simp only [Pi.neg_apply, inner_neg_left, inner_neg_right, neg_neg]
  constructor
  · refine ⟨integrable_pair_test mp hp hp1 (fun ij => Real.exp ⟪S ij.1, S ij.2⟫), ?_⟩
    rw [replica_eq_inner mp hp hp1]
    exact hfK
  · refine ⟨integrable_pair_test mp hp hp1 (fun ij => Real.exp (-⟪S ij.1, S ij.2⟫)), ?_⟩
    have hineq := integral_mono (hfg.add hfg) (hf.add hg)
      (fun z => show f z * g z + f z * g z ≤ f z * f z + g z * g z by
        nlinarith [sq_nonneg (f z - g z)])
    simp only [Pi.add_apply] at hineq
    rw [integral_add hfg hfg, integral_add hf hg, heq] at hineq
    have hb : (∫ z, f z * g z ∂μ) ≤ K := by linarith
    have he := replica_eq_inner (ρ := ρ) mp hp hp1 S (-S)
    simp only [Pi.neg_apply, inner_neg_right] at he
    exact he.trans_le hb

end UniqueCFT.Observation.Collision
end
