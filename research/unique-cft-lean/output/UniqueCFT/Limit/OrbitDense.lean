module

public import UniqueCFT.Limit.OrbitFixed
public import UniqueCFT.Analysis.Incommensurable
import IsingI.LawUnique

/-! Continuity of the scale orbit of an actual tangent and the
two-generator criterion for a fixed tangent. No convergence of either
complete geometric lattice sequence is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology BoundedContinuousFunction
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {a : ℕ → ℝ} {s b d : ℝ}

/-- Continuity along convergent scales follows from the varying-mesh law
by a diagonal choice of lattice spacings for each bounded observable. -/
theorem tendsto_transportLaw (ht : IsSubsequentialScalingLimit ν p a μ)
    {r : ℕ → ℝ} (hr : ∀ j, 0 < r j) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun j => transportLaw p μ (r j) (hr j)) atTop (𝓝 (transportLaw p μ s hs)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro G
  let obs (ρ : FieldLaw) := ∫ ω, G ω ∂ρ.toMeasure
  have happrox (j : ℕ) : ∃ k : ℕ, j ≤ k ∧
      dist (obs (normalizedFieldLaw ν p (r j * a k))) (obs (transportLaw p μ (r j) (hr j))) <
        1 / ((j : ℝ) + 1) := by
    have hj := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (transport_const ht (hr j)).2 G
    exact ((eventually_ge_atTop j).and (Metric.tendsto_nhds.mp hj _ (by positivity))).exists
  choose k hk hsmall using happrox
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hlim := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (transport_limit (reindex_limit ht hkt) hr hs h).2 G
  have hzero : Tendsto (fun j => obs (normalizedFieldLaw ν p (r j * a (k j))) -
      obs (transportLaw p μ (r j) (hr j))) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← dist_eq_norm]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hsmall j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def, obs, sub_sub_cancel, sub_zero] using hlim.sub hzero

/-- The orbit of a tangent in the fixed probe is a continuous path of laws. -/
theorem continuous_transportLaw (ht : IsSubsequentialScalingLimit ν p a μ) :
    Continuous (fun s : Set.Ioi (0 : ℝ) => transportLaw p μ s.val s.property) := by
  apply continuous_iff_continuousAt.mpr
  intro s
  apply tendsto_of_seq_tendsto
  intro u hu
  exact tendsto_transportLaw ht (r := fun j => (u j).val) (fun j => (u j).property)
    s.property ((continuous_subtypeVal.tendsto s).comp hu)

/-- Fixing the dilation by s fixes every nonnegative integral power. -/
theorem transportLaw_fixed_pow (ht : IsSubsequentialScalingLimit ν p a μ)
    (hs : 0 < s) (h : transportLaw p μ s hs = μ) (n : ℕ) :
    transportLaw p μ (s ^ n) (pow_pos hs n) = μ := by
  induction n with
  | zero => simpa only [pow_zero] using transportLaw_one ht
  | succ n ih =>
    have he := transportLaw_mul ht (pow_pos hs n) hs
    rw [h, ih] at he
    simpa only [pow_succ] using he.symm

/-- The quotient of two stabilizing factors also stabilizes the law. -/
theorem transportLaw_fixed_div (ht : IsSubsequentialScalingLimit ν p a μ)
    (hb : 0 < b) (hd : 0 < d) (hb' : transportLaw p μ b hb = μ)
    (hd' : transportLaw p μ d hd = μ) :
    transportLaw p μ (b / d) (div_pos hb hd) = μ := by
  have he := transportLaw_mul ht (div_pos hb hd) hd
  rw [hd'] at he
  simpa only [div_mul_cancel₀ _ hd.ne', hb'] using he

/-- An actual tangent fixed by two scales whose logarithms are
incommensurable is fixed by every positive scale. -/
theorem fixed_of_two_scales (ht : IsSubsequentialScalingLimit ν p a μ)
    (hb : 1 < b) (hd : 1 < d) (hirr : Irrational (Real.log b / Real.log d))
    (hb' : transportLaw p μ b (zero_lt_one.trans hb) = μ)
    (hd' : transportLaw p μ d (zero_lt_one.trans hd) = μ) : IsFixedTangent p μ := by
  intro s hs
  have hb0 := zero_lt_one.trans hb
  have hd0 := zero_lt_one.trans hd
  obtain ⟨n, m, _, _, h⟩ := geometric_ratio_tendsto hb hd hirr hs
  have hp (j : ℕ) : 0 < b ^ n j / d ^ m j :=
    div_pos (pow_pos hb0 _) (pow_pos hd0 _)
  apply IsingI.law_limit_unique (tendsto_transportLaw ht hp hs h)
  refine tendsto_const_nhds.congr fun j => ?_
  exact (transportLaw_fixed_div ht (pow_pos hb0 _) (pow_pos hd0 _)
    (transportLaw_fixed_pow ht hb0 hb' (n j)) (transportLaw_fixed_pow ht hd0 hd' (m j))).symm

/-- It suffices to check two finite mesh dilations on one tangent. -/
theorem fixed_iff_two_three (ht : IsSubsequentialScalingLimit ν p a μ) :
    IsFixedTangent p μ ↔
      transportLaw p μ 2 (by norm_num) = μ ∧ transportLaw p μ 3 (by norm_num) = μ := by
  exact ⟨fun h => ⟨h 2 (by norm_num), h 3 (by norm_num)⟩,
    fun h => fixed_of_two_scales ht (by norm_num) (by norm_num)
      irrational_log_two_div_log_three h.1 h.2⟩

end UniqueCFT
end
