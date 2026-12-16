module

public import UniqueCFT.Limit.OrbitFixed
import UniqueCFT.Limit.Unit
import UniqueCFT.Field.Scale
import IsingI.Moments

/-! Uniform control of the lattice standard-deviation ratio on a compact
set of positive dilations. The tangent formula applies along any convergent
sequence of field laws, even before scale covariance is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter MeasureTheory
open scoped Topology
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {a r : ℕ → ℝ} {s Δ : ℝ} {K : Set ℝ}

/-- Multipliers may vary with the mesh and converge from either side. -/
theorem moving_ratio_limit (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun j => normalization ν p (r j * a j) / normalization ν p (a j))
      atTop (𝓝 (tangentRatio p μ s hs)) := by
  have hnear : Tendsto (fun j => r j / s) atTop (𝓝 1) := by
    simpa only [div_self hs.ne'] using h.div_const s
  have hx := transport_const ht hs
  have hlim := nearby_ratio_limit hx (fun j => div_pos (hr j) hs) hnear
  simp only [← mul_assoc, div_mul_cancel₀ _ hs.ne'] at hlim
  have hm := hlim.mul (tangent_ratio_limit ht hs).2
  rw [one_mul] at hm
  refine hm.congr' ?_
  filter_upwards [IsingI.eventually_normalization_pos ν p hx.1] with j hj
  exact div_mul_div_cancel₀ hj.ne'

/-- Diagonal approximation by lattice ratios proves continuity of the
tangent ratio without uniform integrability in a varying Schwartz test. -/
theorem tendsto_tangentRatio (ht : IsSubsequentialScalingLimit ν p a μ)
    (hr : ∀ j, 0 < r j) (hs : 0 < s) (h : Tendsto r atTop (𝓝 s)) :
    Tendsto (fun j => tangentRatio p μ (r j) (hr j)) atTop (𝓝 (tangentRatio p μ s hs)) := by
  let Z (t : ℝ) (j : ℕ) := normalization ν p (t * a j) / normalization ν p (a j)
  have happrox (j : ℕ) : ∃ k : ℕ, j ≤ k ∧
      dist (Z (r j) k) (tangentRatio p μ (r j) (hr j)) < 1 / ((j : ℝ) + 1) := by
    have hj := (tangent_ratio_limit ht (hr j)).2
    exact ((eventually_ge_atTop j).and (Metric.tendsto_nhds.mp hj _ (by positivity))).exists
  choose k hk hsmall using happrox
  have hkt : Tendsto k atTop atTop := tendsto_atTop_mono hk tendsto_id
  have hlim := moving_ratio_limit (reindex_limit ht hkt) hr hs h
  have hzero : Tendsto (fun j => Z (r j) (k j) - tangentRatio p μ (r j) (hr j))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← dist_eq_norm]
    exact squeeze_zero (fun _ => dist_nonneg) (fun j => (hsmall j).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  simpa only [Function.comp_def, Z, sub_sub_cancel, sub_zero] using hlim.sub hzero

/-- Continuity of the ratio cocycle in the dilation parameter. -/
theorem continuous_tangentRatio (ht : IsSubsequentialScalingLimit ν p a μ) :
    Continuous (fun t : Set.Ioi (0 : ℝ) => tangentRatio p μ t.val t.property) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  apply tendsto_of_seq_tendsto
  intro u hu
  exact tendsto_tangentRatio ht (r := fun j => (u j).val) (fun j => (u j).property)
    t.property ((continuous_subtypeVal.tendsto t).comp hu)

/-- On each convergent mesh sequence the ratio formula is uniform on all
compact windows of positive scale factors. -/
theorem uniform_tangent_ratio (ht : IsSubsequentialScalingLimit ν p a μ)
    (hK : IsCompact K) (hp : ∀ t ∈ K, 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t : ℝ, ∀ ht' : t ∈ K,
      |normalization ν p (t * a j) / normalization ν p (a j) -
        tangentRatio p μ t (hp t ht')| < ε := by
  by_contra hbad
  obtain ⟨k, hk, hfail⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  simp only [not_forall] at hfail
  choose r hr he using hfail
  obtain ⟨s, hs, l, hl, h⟩ := hK.tendsto_subseq hr
  have hpos (j) := hp _ (hr (l j))
  have h₁ := moving_ratio_limit (reindex_limit ht (hk.comp hl.tendsto_atTop))
    (r := r ∘ l) hpos (hp s hs) h
  have h₂ := tendsto_tangentRatio ht (r := r ∘ l) hpos (hp s hs) h
  have hm := (h₁.sub h₂).abs
  rw [sub_self, abs_zero] at hm
  obtain ⟨j, hj⟩ := (hm.eventually (gt_mem_nhds hε)).exists
  exact he (l j) hj

/-- A scale-covariant tangent determines the power in the ratio formula
along its defining sequence. -/
theorem tangentRatio_eq_rpow (ht : IsSubsequentialScalingLimit ν p a μ)
    (hμ : IsScaleCovariant μ Δ) (hs : 0 < s) :
    tangentRatio p μ s hs = s ^ Δ := by
  have hv := (IsingI.mixed_moments_converge ν p a μ ht).2
  have hm := mixedMoment_dilation hμ hs (fun _ : Fin 2 => p.test)
  simp only [mixedMoment, Fin.prod_const, hv.2.2, mul_one] at hm
  unfold tangentRatio
  rw [hm, Real.sqrt_sq (Real.rpow_pos_of_pos hs _).le, Real.rpow_sub hs,
    Real.rpow_ofNat, mul_div_cancel₀ _ (pow_pos hs 3).ne']

/-- Uniform power law along any mesh whose tangent is scale covariant. -/
theorem uniform_ratio_of_scale_covariant (ht : IsSubsequentialScalingLimit ν p a μ)
    (hμ : IsScaleCovariant μ Δ) (hK : IsCompact K) (hp : ∀ t ∈ K, 0 < t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ t ∈ K,
      |normalization ν p (t * a j) / normalization ν p (a j) - t ^ Δ| < ε := by
  filter_upwards [uniform_tangent_ratio ht hK hp hε] with j hj t h
  rw [← tangentRatio_eq_rpow ht hμ (hp t h)]
  exact hj t h

/-- Regular variation of an actual lattice normalization is uniform on
compact sets of positive scales, independently of full convergence in law. -/
theorem uniform_scaling_exponent (hΔ : HasScalingExponent ν p Δ)
    (hK : IsCompact K) (hp : ∀ t ∈ K, 0 < t) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ t ∈ K,
      |normalization ν p (t * b) / normalization ν p b - t ^ Δ| < ε := by
  apply eventually_of_vanishing_mesh
  intro a ha
  by_contra hbad
  obtain ⟨k, hk, hfail⟩ := exists_seq_forall_of_frequently (not_eventually.mp hbad)
  obtain ⟨l, μ, _, ht⟩ := IsingI.exists_weakly_convergent_subsequence ν p
    (a ∘ k) ⟨fun j => ha.1 _, ha.2.comp hk⟩
  have hm : Tendsto ((a ∘ k) ∘ l) atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht.1.2, Eventually.of_forall ht.1.1⟩
  obtain ⟨j, hj⟩ := (uniform_tangent_ratio ht hK hp hε).exists
  apply hfail (l j)
  intro t h
  have heq := tendsto_nhds_unique (tangent_ratio_limit ht (hp t h)).2 ((hΔ t (hp t h)).comp hm)
  rw [← heq]
  exact hj t h

end UniqueCFT
end
