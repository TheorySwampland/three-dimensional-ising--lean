module

public import UniqueCFT.Field.MomentDeterminationLaplace
import Mathlib.Analysis.Normed.Group.Tannery
import NonzeroQFT.MomentCutoff
import NonzeroQFT.InsertionOSEndpointEnvelope
import IsingI.Moments

/-! Convergence of the Laplace functional on the original lattice sequence.
The even moments of a compact test are dominated uniformly by the summable
exponential series for a single compact envelope's second moment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (integrable_probeFieldLaw_of_continuous)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.InsertionOS (exists_compact_envelope)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- View the cutoff law itself as a constant sequence of positive meshes. -/
theorem mixed_moments_constant (ν : CriticalState) (p : NormalizationTest) {u : ℝ} (hu : 0 < u) :
    MixedMomentsConverge ν p (fun _ => u) (normalizedFieldLaw ν p u) := by
  intro n f
  have hc : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const (f i)
  have hi := integrable_probeFieldLaw_of_continuous ν.val (IsingI.asProbe p) hu hc
  exact ⟨hi, fun _ => hi, tendsto_const_nhds⟩

/-- The same even series represents both cutoff and limiting Laplace functionals. -/
theorem fieldLaplace_hasSum_of_convergence (hm : MixedMomentsConverge ν p a μ)
    (ha : ∀ j, 0 < a j) {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    HasSum (fun n : ℕ => (∫ ω : TemperedField, (ω f) ^ (2 * n) ∂μ.toMeasure) /
      ((2 * n).factorial : ℝ)) (fieldLaplace μ f) := by
  obtain ⟨g, hg, _, hdom⟩ := exists_compact_envelope f hf isOpen_univ (Set.subset_univ _)
  apply (wick_moment_bound_of_convergence (ν := ν) hm ha hg hdom).hasSum_exp_of_odd
    (continuous_eval_const f).measurable
  · exact fun n => by simpa only [Fin.prod_const] using (hm (2 * n) (fun _ => f)).1
  · intro n
    have h0 : mixedMoment μ (fun _ : Fin (2 * n + 1) => f) = 0 :=
      tendsto_nhds_unique (hm _ _).2.2 (tendsto_const_nhds.congr fun j =>
        (normalized_mixedMoment_eq_zero_of_odd ν p (ha j) ⟨n, rfl⟩ (fun _ => f)).symm)
    simpa only [mixedMoment, Fin.prod_const] using h0

/-- Weak convergence along a positive vanishing mesh gives convergence of
the unbounded Laplace functional on every signed compact test. -/
theorem tendsto_fieldLaplace (hμ : IsSubsequentialScalingLimit ν p a μ)
    {f : RealTest} (hf : HasCompactSupport (⇑f)) :
    Tendsto (fun j => fieldLaplace (normalizedFieldLaw ν p (a j)) f)
      atTop (𝓝 (fieldLaplace μ f)) := by
  have hm := (IsingI.mixed_moments_converge ν p a μ hμ).1
  obtain ⟨g, hg, _, hdom⟩ := exists_compact_envelope f hf isOpen_univ (Set.subset_univ _)
  let law := fun j => normalizedFieldLaw ν p (a j)
  let V := fun ρ : FieldLaw => ∫ ω : TemperedField, (ω g) ^ 2 ∂ρ.toMeasure
  let m := fun (ρ : FieldLaw) (n : ℕ) => (∫ ω : TemperedField, (ω f) ^ (2 * n) ∂ρ.toMeasure) /
    ((2 * n).factorial : ℝ)
  have hV : Tendsto (fun j => V (law j)) atTop (𝓝 (V μ)) := by
    simpa only [mixedMoment, Fin.prod_const] using (hm 2 (fun _ => g)).2.2
  have hm' (n : ℕ) : Tendsto (fun j => m (law j) n) atTop (𝓝 (m μ n)) := by
    simpa only [mixedMoment, Fin.prod_const] using
      (hm (2 * n) (fun _ => f)).2.2.div_const ((2 * n).factorial : ℝ)
  have hcut (j : ℕ) := mixed_moments_constant ν p (hμ.1.1 j)
  have hbound : ∀ᶠ j in atTop, ∀ n, ‖m (law j) n‖ ≤ ((V μ + 1) / 2) ^ n / (n.factorial : ℝ) := by
    filter_upwards [hV.eventually (gt_mem_nhds (lt_add_one (V μ)))] with j hj
    intro n
    have hw := wick_moment_bound_of_convergence (ν := ν) (hcut j)
      (fun _ => hμ.1.1 j) hg hdom
    have h0 : 0 ≤ m (law j) n :=
      div_nonneg (integral_nonneg fun _ => Even.pow_nonneg (even_two_mul _) _) (by positivity)
    rw [Real.norm_of_nonneg h0]
    refine (hw.coefficient_le n).trans (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ?_ (div_le_div_of_nonneg_right (le_of_lt hj) (by norm_num)) n)
      (by positivity))
    exact div_nonneg (integral_nonneg fun _ => sq_nonneg _) (by norm_num)
  have ht := tendsto_tsum_of_dominated_convergence (f := fun j => m (law j)) (g := m μ)
    (Real.summable_pow_div_factorial ((V μ + 1) / 2)) hm' hbound
  have hs : HasSum (m μ) (fieldLaplace μ f) :=
    fieldLaplace_hasSum_of_convergence (ν := ν) hm hμ.1.1 hf
  rw [hs.tsum_eq] at ht
  exact ht.congr fun j => (fieldLaplace_hasSum_of_convergence (ν := ν) (hcut j)
    (fun _ => hμ.1.1 j) hf).tsum_eq

end UniqueCFT
end
