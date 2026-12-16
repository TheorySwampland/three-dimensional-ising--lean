module

public import Mathlib.Analysis.InnerProductSpace.Orthonormal
public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp

/-! A uniform essential bound on the image of a Hilbert unit ball
controls the sum of squared norms on every finite orthonormal family.
A countable dense set of coefficients suffices for the pointwise
argument even if the domain Hilbert space is not separable. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open MeasureTheory TopologicalSpace Filter Set
open scoped RealInnerProductSpace

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {A : H →L[ℝ] Lp ℝ 2 μ} {C : ℝ} {n : ℕ}

private theorem combine (A : H →L[ℝ] Lp ℝ 2 μ) (u : Fin n → H) (c : Fin n → ℝ) :
    ∀ᵐ ω ∂μ, (A (∑ i, c i • u i)) ω = ∑ i, c i * (A (u i)) ω := by
  rw [map_sum]
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i => A (c i • u i)),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul (c i) (A (u i)))] with ω he hc
  rw [he,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]
  exact hc i

private theorem all_coefficients (h : ∀ x, ∀ᵐ ω ∂μ, |A x ω| ≤ C * ‖x‖) (u : Fin n → H) :
    ∀ᵐ ω ∂μ, ∀ c : Fin n → ℝ,
      |∑ i, c i * (A (u i)) ω| ≤ C * ‖∑ i, c i • u i‖ := by
  let d := denseSeq (Fin n → ℝ)
  have he (j : ℕ) : ∀ᵐ ω ∂μ,
      |∑ i, d j i * (A (u i)) ω| ≤ C * ‖∑ i, d j i • u i‖ := by
    filter_upwards [h (∑ i, d j i • u i),combine A u (d j)] with ω hh ha
    rwa [← ha]
  filter_upwards [ae_all_iff.mpr he] with ω hω c
  have hc : IsClosed {a : Fin n → ℝ |
      |∑ i, a i * (A (u i)) ω| ≤ C * ‖∑ i, a i • u i‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  exact hc.closure_subset_iff.mpr (range_subset_iff.mpr hω) (denseRange_denseSeq _ c)

theorem pointwise (h : ∀ x, ∀ᵐ ω ∂μ, |A x ω| ≤ C * ‖x‖)
    {u : Fin n → H} (hu : Orthonormal ℝ u) :
    ∀ᵐ ω ∂μ, (∑ i, (A (u i) ω)^2) ≤ C^2 := by
  filter_upwards [all_coefficients h u] with ω hω
  let c : Fin n → ℝ := fun i => A (u i) ω
  let x := ∑ i, c i • u i
  have he : ‖x‖^2 = ∑ i, c i ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simpa only [RCLike.conj_to_real,sq] using hu.inner_sum c c Finset.univ
  have ht : ‖x‖^2 ≤ C * ‖x‖ := by
    rw [he]
    simp only [sq]
    exact (le_abs_self _).trans (hω c)
  rw [show (∑ i, (A (u i) ω)^2) = ‖x‖^2 from he.symm]
  nlinarith only [ht,sq_nonneg (C-‖x‖)]

theorem frame [IsProbabilityMeasure μ] (h : ∀ x, ∀ᵐ ω ∂μ, |A x ω| ≤ C * ‖x‖)
    {u : Fin n → H} (hu : Orthonormal ℝ u) : (∑ i, ‖A (u i)‖^2) ≤ C^2 := by
  have hi (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun ω => (A (u i) ω)^2) μ := (Lp.memLp _).integrable_sq
  have he (x : H) : ‖A x‖^2 = ∫ ω, (A x ω)^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp only [Real.inner_apply,sq]
  simp_rw [he]
  rw [← integral_finsetSum _ hi]
  exact (integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _) (pointwise h hu)).trans_eq
    (by simp)

end UniqueCFT.CompactBound
end
