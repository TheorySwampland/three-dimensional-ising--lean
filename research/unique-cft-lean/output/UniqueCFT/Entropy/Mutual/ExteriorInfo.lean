module

public import UniqueCFT.Entropy.Mutual.ExteriorTrace
public import UniqueCFT.Entropy.Mutual.Limit
import Mathlib.Tactic.Positivity

/-! Remote information vanishes under a uniform product bound. The test
maximizing the trace pairing is selected in each finite volume separately,
so no compactness of the varying exterior spaces is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Mutual.Remote

open Matrix MeasureTheory Filter Metric
open scoped Topology Matrix.Norms.L2Operator

theorem exists_max_test {A : Type*} [Fintype A] [DecidableEq A] (M : Matrix A A ℝ) :
    ∃ Y : Matrix A A ℝ, ‖Y‖ ≤ 1 ∧ ∀ X, |(M * X).trace| ≤ |(M * Y).trace| * ‖X‖ := by
  have hc : Continuous (fun X : Matrix A A ℝ => |(M * X).trace|) := by fun_prop
  obtain ⟨Y, hy, hY⟩ := (isCompact_closedBall (0 : Matrix A A ℝ) 1).exists_isMaxOn
    ⟨0, mem_closedBall_self zero_le_one⟩ hc.continuousOn
  rw [mem_closedBall, dist_zero_right] at hy
  refine ⟨Y, hy, fun X => ?_⟩
  by_cases h : X = 0
  · simp [h]
  have hx := norm_pos_iff.mpr h
  have hz : ‖X‖⁻¹ • X ∈ closedBall (0 : Matrix A A ℝ) 1 := by
    rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hx), inv_mul_cancel₀ hx.ne']
  have hu : |(M * (‖X‖⁻¹ • X)).trace| ≤ |(M * Y).trace| := hY hz
  rw [mul_smul_comm, trace_smul, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hx), ← div_eq_inv_mul] at hu
  exact (div_le_iff₀ hx).mp hu

namespace Separation

variable {I ι : Type*} [DecidableEq ι] {l : Filter I} {ν : ProbabilityMeasure (ι → Bool)}
    {μ : I → ProbabilityMeasure (ι → Bool)} {v b : I → Finset ι} {s : Finset ι}

theorem tendsto_info (h : Separation l ν μ v b) (hd : ∀ i, Disjoint s (b i))
    {C : ℝ} (hc : ∀ᶠ i in l, ProductBound (finiteJoint (μ i) (v i) (hd i)) C) :
    Tendsto (fun i => info (finiteJoint (μ i) (v i) (hd i))) l (𝓝 0) := by
  let ρ := fun i => finiteJoint (μ i) (v i) (hd i)
  choose X hX he using fun i => exists_max_test (ρ i - product (ρ i))
  have ht := (h.tendsto_trace hd X hX).abs
  rw [abs_zero] at ht
  refine tendsto_info_of_close (I := fun _ => Pattern s) (J := fun i => Pattern (b i))
    (ρ := ρ) (C := C) ht ?_
  filter_upwards [hc] with i hi
  exact ⟨finiteJoint_posSemidef _ _ _, trace_finiteJoint _ _ _, hi, abs_nonneg _, he i⟩

theorem tendsto_cmi (h : Separation l ν μ v b) (hd : ∀ i, Disjoint s (b i))
    {C : ℝ} (hc : ∀ᶠ i in l, ProductBound (finiteJoint (μ i) (v i) (hd i)) C) :
    Tendsto (fun i => cmi (finiteEntropy (μ i) (v i)) s ∅ (b i)) l (𝓝 0) := by
  refine (h.tendsto_info hd hc).congr' ?_
  filter_upwards [h.away s] with i hi
  exact (cmi_finiteEntropy_eq_info (μ i) (v i) (hd i) hi.2).symm

end Separation
end UniqueCFT.Entropy.Mutual.Remote
end
