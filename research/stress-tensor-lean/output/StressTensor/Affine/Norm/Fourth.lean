module

public import StressTensor.Affine.Norm.Conditional
public import StressTensor.Affine.Norm.Series
import StressTensor.Affine.Chaos.Main
import Mathlib.Tactic.Positivity

/-! Fourth moments of the differentiated mixture by Fatou's lemma
applied to the signed two-signal Gaussian inequality. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Norm

open Filter MeasureTheory UniqueCFT.Observation.Mixture
open ProbabilityTheory (stdGaussian)
open Translation (IntegralBound)
open scoped Topology

theorem bound_limit {X J : Type*} [MeasurableSpace X] {ρ : Measure X}
    {l : Filter J} [l.IsCountablyGenerated] [l.NeBot]
    {F : J → X → ℝ} {f : X → ℝ} {B : J → ℝ} {b : ℝ}
    (hF : ∀ i, IntegralBound ρ (F i) (B i)) (hpos : ∀ i x, 0 ≤ F i x)
    (hf : ∀ x, Tendsto (fun i => F i x) l (𝓝 (f x))) (hb : Tendsto B l (𝓝 b))
    (hb' : 0 ≤ b) : IntegralBound ρ f b := by
  have hn : 0 ≤ᵐ[ρ] f :=
    .of_forall fun x => ge_of_tendsto (hf x) (.of_forall fun i => hpos i x)
  have hm := aemeasurable_of_tendsto_metrizable_ae l (fun i => (hF i).integrable.aemeasurable)
    (.of_forall hf)
  have hl : (∫⁻ x, ENNReal.ofReal (f x) ∂ρ) ≤ ENNReal.ofReal b := by
    refine le_trans (lintegral_mono fun x =>
      ((ENNReal.continuous_ofReal.tendsto _).comp (hf x)).liminf_eq.symm.le) ?_
    refine (lintegral_liminf_le' (u := l)
      (fun i => (hF i).integrable.aemeasurable.ennreal_ofReal)).trans ?_
    refine le_trans ?_ ((ENNReal.continuous_ofReal.tendsto _).comp hb).liminf_eq.le
    refine liminf_le_liminf (.of_forall fun i => ?_)
    rw [← ofReal_integral_eq_lintegral_ofReal (hF i).integrable (.of_forall (hpos i))]
    exact ENNReal.ofReal_le_ofReal (hF i).le
  have hi : Integrable f ρ := ⟨hm.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hn).mpr (hl.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ENNReal.ofReal_le_ofReal_iff hb'] at hl
  exact ⟨hi, hl⟩

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
  (p : Ω → ℝ) (S V : Ω → EuclideanSpace ℝ I)
  (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

include hp h1

theorem density_slope_tendsto (y : EuclideanSpace ℝ I) :
    Tendsto (fun a : ℝ => (density p (S + a • V) y - density p S y) / a)
      (𝓝[≠] 0) (𝓝 (tangentDensity p S V y)) := by
  have h := Local.density_derivative p V hp h1 (s := fun a : ℝ => S + a • V)
    (t := 0) (fun i => by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (V i)).const_add (S i))) y
  rw [Local.weighted_score _ _ _ _ (density_pos p _ hp h1 y).ne'] at h
  simpa only [zero_add, zero_smul, add_zero, smul_eq_mul, div_eq_inv_mul, tangentDensity] using
    h.tendsto_slope_zero

theorem tangent_fourth :
    IntegralBound (stdGaussian (EuclideanSpace ℝ I)) (fun y => tangentDensity p S V y ^ 4)
      (energy p S V ^ 2) := by
  refine bound_limit (F := fun (a : ℝ) y =>
    ((density p (S + a • V) y - density p S y) / a) ^ 4) ?_
    (fun _ _ => by positivity) (fun y => (density_slope_tendsto p S V hp h1 y).pow 4)
    ((energy_limit p S V hp h1).pow 2) (sq_nonneg _)
  intro a
  obtain ⟨hi, hb⟩ := Chaos.density_difference_fourth p p (S + a • V) S
  simp only [div_pow, integral_div]
  refine ⟨hi.div_const _, ?_⟩
  rw [integral_div, ← pow_mul, show 2 * 2 = 4 from rfl]
  exact div_le_div_of_nonneg_right hb (show 0 ≤ a ^ 4 by positivity)

end StressTensor.Affine.Norm
end
