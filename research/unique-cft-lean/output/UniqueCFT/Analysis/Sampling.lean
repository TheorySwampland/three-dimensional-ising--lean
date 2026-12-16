module

public import Mathlib.Topology.MetricSpace.Pseudo.Basic
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-! Two abstract transfer lemmas for moving discretizations. -/

@[expose] public section
namespace UniqueCFT

open Filter Metric
open scoped Topology

/-- The grid map need not be injective. Samples close to the target point
bracket the desired limit, and the oscillation between converging sites
vanishes on every subsequence. -/
theorem tendsto_of_bracketing_samples {X Y : Type*} [PseudoMetricSpace X]
    {x : X} {c : ℝ} {P : ℕ → Y → X} {G : ℕ → Y → ℝ} {u : ℕ → Y}
    (hs : ∀ δ ε : ℝ, 0 < δ → 0 < ε → ∀ᶠ j in atTop,
      (∃ y, dist (P j y) x < δ ∧ G j y < c + ε) ∧
      (∃ y, dist (P j y) x < δ ∧ c - ε < G j y))
    (hincr : ∀ s : ℕ → ℕ, Tendsto s atTop atTop → ∀ v : ℕ → Y,
      Tendsto (fun j => P (s j) (v j)) atTop (𝓝 x) →
      Tendsto (fun j => G (s j) (u (s j)) - G (s j) (v j)) atTop (𝓝 0)) :
    Tendsto (fun j => G j (u j)) atTop (𝓝 c) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he := half_pos hε
  have hosc : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ j in atTop, ∀ y,
      dist (P j y) x < δ → |G j (u j) - G j y| < ε / 2 := by
    by_contra hbad
    obtain ⟨d, _, hd, hd₀⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    have hfail (n : ℕ) : ∃ j, n ≤ j ∧ ∃ y, dist (P j y) x < d n ∧
        ε / 2 ≤ |G j (u j) - G j y| := by
      have hf : ¬ ∀ᶠ j in atTop, ∀ y,
          dist (P j y) x < d n → |G j (u j) - G j y| < ε / 2 :=
        fun h => hbad ⟨d n, hd n, h⟩
      obtain ⟨j, hj, hy⟩ := frequently_atTop.mp (not_eventually.mp hf) n
      push Not at hy
      exact ⟨j, hj, hy⟩
    choose s hs' v hv hlarge using hfail
    have ht : Tendsto s atTop atTop := tendsto_atTop_mono hs' tendsto_id
    have hp := tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hv j).le) hd₀)
    have hk := (tendsto_zero_iff_abs_tendsto_zero _).mp (hincr s ht v hp)
    obtain ⟨j, hj⟩ := (hk.eventually_lt_const he).exists
    exact (hlarge j).not_gt hj
  obtain ⟨δ, hδ, ho⟩ := hosc
  filter_upwards [hs δ (ε / 2) hδ he, ho] with j hj hj'
  obtain ⟨⟨y, hy, huy⟩, z, hz, hlz⟩ := hj
  rw [Real.dist_eq, abs_lt]
  constructor
  · linarith only [(abs_lt.mp (hj' z hz)).1, hlz]
  · linarith only [(abs_lt.mp (hj' y hy)).2, huy]

/-- Moving arguments detect local uniform convergence of possibly
discontinuous approximants to a continuous function. -/
theorem locally_uniform_of_converging_arguments {X Y ι : Type*}
    [TopologicalSpace X] [FirstCountableTopology X] [PseudoMetricSpace Y]
    {F : ι → X → Y} {f : X → Y} {s : Set X} {l : Filter ι} [l.IsCountablyGenerated]
    (hf : ContinuousOn f s)
    (h : ∀ x ∈ s, ∀ k : ℕ → ι, Tendsto k atTop l →
      ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (fun j => F (k j) (u j)) atTop (𝓝 (f x))) :
    TendstoLocallyUniformlyOn F f l s := by
  rw [tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  apply tendsto_iff_seq_tendsto.mpr
  intro y hy
  obtain ⟨hi, hu⟩ := tendsto_prod_iff'.mp hy
  have hF := h x hx _ hi _ (hu.mono_right nhdsWithin_le_nhds)
  have hf' := (hf x hx).tendsto.comp hu
  apply tendsto_uniformity_iff_dist_tendsto_zero.mpr
  simpa only [dist_self, Function.comp_def] using hf'.dist hF

end UniqueCFT

