module

public import UniqueCFT.Lattice.Even.WickIntegral
public import Mathlib.MeasureTheory.Function.L2Space
import NonzeroQFT.RegularityOrder

/-! Uniform L² domination of sampled spin correlations at every order.
The majorant is independent of both the mesh and the sampling rule.
After pointwise convergence on separated insertions there is no
separate diagonal removal step. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config ae_distinctAxisProjections)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : ℝ}

/-- Almost every tuple in a bounded observation consists of distinct
points in the prescribed physical ball. -/
theorem ae_configuration (R : ℝ) (k : ℕ) :
    ∀ᵐ x ∂configurationVolume R k, Function.Injective x ∧ ∀ i, ‖x i‖ ≤ R := by
  rw [configurationVolume, localVolume, ← Measure.restrict_pi_pi]
  filter_upwards [ae_restrict_of_ae (ae_injective_config k),
    ae_restrict_mem (MeasurableSet.univ_pi (fun _ => measurableSet_closedBall))]
      with x hx hb
  exact ⟨hx, fun i => by simpa [Metric.mem_closedBall] using hb i (Set.mem_univ i)⟩

/-- Distinct projections on every axis are a full-measure condition
for the bounded product volume. -/
theorem ae_distinct_coordinates (R : ℝ) (k : ℕ) :
    ∀ᵐ x ∂configurationVolume R k, ∀ i : Fin 3, Function.Injective (fun j => x j i) := by
  rw [configurationVolume, localVolume, ← Measure.restrict_pi_pi]
  exact ae_restrict_of_ae (ae_distinctAxisProjections k)

theorem measurable_spinMomentDensity (ν : CriticalState) (p : NormalizationTest)
    {a : ℝ} (P : Grid a) (k : ℕ) :
    Measurable (fun x : Config 2 k => spinMomentDensity ν p a (P.site ∘ x)) :=
  (measurable_of_countable (spinMomentDensity ν p a (n := k))).comp
    (Measurable.of_eval fun i => P.measurable.comp (measurable_pi_apply i))

/-- Uniform envelope on the full-measure set of separated tuples. No
lower bound on the gaps is required, and k may be zero. -/
theorem spinMomentDensity_majorant (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (k : ℕ) :
    ∃ g : Config 2 k → ℝ, MemLp g 2 (configurationVolume R k) ∧
      ∀ᶠ n in atTop, ∀ (P : Grid (mesh n)) (x : Config 2 k),
        Function.Injective x → (∀ i, ‖x i‖ ≤ R) →
          |spinMomentDensity ν p (mesh n) (P.site ∘ x)| ≤ g x := by
  rcases Nat.even_or_odd k with ⟨m, hm⟩ | hk
  · rw [show k = m * 2 by omega]
    obtain ⟨β, C, _, hβ, _, hb⟩ := pair_bound hμ hK (show 0 < 2 * R by positivity)
    refine ⟨_, memLp_wickMajorant hβ C R m, ?_⟩
    filter_upwards [hb] with n hn
    intro P x hx hd
    refine (spinMomentDensity_wick ν p _ m _).trans
      (pairedSum_mono (fun i j => pair_nonneg ν p P P (x := x i) (y := x j)) ?_)
    intro i j hij
    exact hn P P _ _ (hx.ne hij) ((norm_sub_le _ _).trans (by linarith [hd i, hd j]))
  · refine ⟨0, MemLp.zero, Eventually.of_forall fun _ _ _ _ _ => ?_⟩
    rw [spinMomentDensity_odd ν p _ hk, abs_zero]
    exact le_rfl

/-- Dominated convergence with a common L² envelope, retaining the
square-error integral used by the tensor comparison. -/
theorem tendsto_sq_error_of_majorant {X : Type*} [MeasurableSpace X] {ρ : Measure X}
    {A : ℕ → X → ℝ} {Y g : X → ℝ}
    (hA : ∀ n, AEStronglyMeasurable (A n) ρ) (hg : MemLp g 2 ρ)
    (hb : ∀ᵐ x ∂ρ, ∀ᶠ n in atTop, |A n x| ≤ g x)
    (hu : ∀ᶠ n in atTop, ∀ᵐ x ∂ρ, |A n x| ≤ g x)
    (ht : ∀ᵐ x ∂ρ, Tendsto (fun n => A n x) atTop (𝓝 (Y x))) :
    Tendsto (fun n => ∫ x, (A n x - Y x) ^ 2 ∂ρ) atTop (𝓝 0) := by
  have hy := aestronglyMeasurable_of_tendsto_ae atTop hA ht
  have hlim : Tendsto (fun n => ∫ x, (A n x - Y x) ^ 2 ∂ρ) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 * g x) ^ 2)
      (Eventually.of_forall fun n => ((hA n).sub hy).pow 2) ?_ (hg.const_mul 2).integrable_sq ?_
    · filter_upwards [hu] with n hn
      filter_upwards [hn, hb, ht] with x hx hx' htx
      have hY : |Y x| ≤ g x := le_of_tendsto htx.abs hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (by linarith)) _
    · filter_upwards [ht] with x hx
      simpa using (hx.sub_const (Y x)).pow 2
  simpa using hlim

/-- Strong L² convergence of the normalized spin moment from its
pointwise convergence at separated physical insertions. -/
theorem tendsto_spinMomentDensity_sq_error (hμ : IsSubsequentialScalingLimit ν p mesh μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : 0 < R) (P : ∀ n, Grid (mesh n))
    (k : ℕ) (ht : ∀ x : Config 2 k, (∀ i : Fin 3, Function.Injective (fun j => x j i)) →
      (∀ i, ‖x i‖ ≤ R) →
      Tendsto (fun n => spinMomentDensity ν p (mesh n) ((P n).site ∘ x)) atTop (𝓝 (K k x))) :
    Tendsto (fun n => ∫ x, (spinMomentDensity ν p (mesh n) ((P n).site ∘ x) - K k x) ^ 2
      ∂configurationVolume R k) atTop (𝓝 0) := by
  obtain ⟨g, hg, hb⟩ := spinMomentDensity_majorant hμ hK hR k
  refine tendsto_sq_error_of_majorant
    (A := fun n x => spinMomentDensity ν p (mesh n) ((P n).site ∘ x))
    (fun n => (measurable_spinMomentDensity ν p (P n) k).aestronglyMeasurable) hg ?_ ?_ ?_
  · exact (ae_configuration R k).mono fun x hx => hb.mono fun n hn => hn (P n) x hx.1 hx.2
  · exact hb.mono fun n hn => (ae_configuration R k).mono fun x hx => hn (P n) x hx.1 hx.2
  · filter_upwards [ae_configuration R k, ae_distinct_coordinates R k] with x hx hd
    exact ht x hd hx.2

end UniqueCFT.Sampling
end
