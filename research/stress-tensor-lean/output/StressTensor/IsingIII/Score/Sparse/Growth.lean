module

public import StressTensor.IsingIII.Score.Sparse.Definition
public import StressTensor.IsingIII.Score.Sparse.FreePattern
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Positivity

/-! Two necessary costs of a rare mean-one weight. Its maximum grows
at least as the reciprocal activity probability, and no bounded sequence
of lattice radii can support it. The latter uses finite energy. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {ν : CriticalState} {r : ℝ → ℕ} {W : Weight}

/-- At every site the weight must reach at least the inverse fourth
power of the spacing on a sufficiently fine mesh. -/
theorem IsLocalWeight.large_value (hW : IsLocalWeight r W)
    (hm : ∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1)
    (hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ∃ σ, 1 ≤ a ^ 4 * W a σ x := by
  filter_upwards [hs] with a ha x
  let F := fun σ => W a σ x
  let S := {σ | F σ ≠ 0}
  have hc : Continuous F := hW.continuous a x
  have hS : MeasurableSet S := (measurableSet_eq_fun hc.measurable
    (measurable_const (a := (0 : ℝ)))).compl
  obtain ⟨τ, _, ht⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.continuousOn
  refine ⟨τ, ?_⟩
  have hj : Integrable F ν.val.toMeasure :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  calc
    1 = ∫ σ, F σ ∂ν.val.toMeasure := (hm a x).symm
    _ ≤ ∫ σ, S.indicator (fun _ => F τ) σ ∂ν.val.toMeasure := by
      refine integral_mono hj ((integrable_const _).indicator hS) fun σ => ?_
      by_cases he : σ ∈ S
      · rw [Set.indicator_of_mem he]
        exact ht (Set.mem_univ σ)
      rw [Set.indicator_of_notMem he]
      exact (not_ne_iff.mp he).le
    _ = ν.val.toMeasure.real S * F τ := by rw [integral_indicator_const _ hS, smul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (ha x) (hW.nonneg _ _ _)

/-- A uniform finite range would give a positive lower bound for the
probability of every nonempty local event. -/
theorem IsLocalWeight.range_diverges (hW : IsLocalWeight r W)
    (hm : ∀ a x, (∫ σ, W a σ x ∂ν.val.toMeasure) = 1)
    (hs : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x, ν.val.toMeasure.real {σ | W a σ x ≠ 0} ≤ a ^ 4) :
    Tendsto r (𝓝[>] (0 : ℝ)) atTop := by
  obtain ⟨p, hp, _, hpat⟩ := pattern_lower ν
  have hz : Tendsto (fun a : ℝ => a ^ 4) (𝓝[>] 0) (𝓝 0) := by
    have ht : Tendsto (fun a : ℝ => a) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using ht.pow 4
  refine tendsto_atTop.mpr fun N => ?_
  filter_upwards [hs, hz.eventually_lt_const (pow_pos hp (box N).card)] with a ha hsmall
  by_contra h
  obtain ⟨τ, hτ⟩ : ∃ τ, W a τ 0 ≠ 0 := by
    by_contra! he
    have := hm a 0
    simp [he] at this
  let S := {σ | W a σ 0 ≠ 0}
  have hS : MeasurableSet S :=
    (measurableSet_eq_fun (hW.continuous a 0).measurable
      (measurable_const (a := (0 : ℝ)))).compl
  have hw : box (r a) ⊆ box N := by
    intro y hy
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc] at hy ⊢
    intro i
    have := hy i
    omega
  have hh : p ^ (box N).card ≤ ∫ σ, pattern (box N) τ σ ∂ν.val.toMeasure := by
    simpa using hpat (box N) τ (fun _ => 1) continuous_const (fun _ => zero_le_one)
      (fun _ _ _ => rfl)
  apply hsmall.not_ge
  refine hh.trans (le_trans ?_ (ha 0))
  change _ ≤ ν.val.toMeasure.real S
  rw [← integral_indicator_one hS]
  refine integral_mono ((continuous_pattern _ _).integrable_of_hasCompactSupport
    (.of_compactSpace _)) ((integrable_const _).indicator hS) fun σ => ?_
  unfold pattern
  split
  next hpatt =>
    have hmem : σ ∈ S := by
      have he := hW.local_eq a 0 σ τ (fun y hy => by simpa using hpatt y (hw hy))
      exact ne_of_eq_of_ne he hτ
    rw [Set.indicator_of_mem hmem]
    exact le_rfl
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

end StressTensor.IsingIII.Score.Sparse
end
