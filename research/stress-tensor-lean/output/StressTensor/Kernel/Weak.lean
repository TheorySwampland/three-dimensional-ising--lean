module

public import UniqueCFT.Entropy.Kosaki.GermRegion
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! Extraction and localization of bounded readings. Weak convergence is
tested against the magnetic field on the realization. The ambient space
need not be separable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Kernel

open Filter Submodule ContinuousLinearMap UniqueCFT.Entropy.Kosaki
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {u : ℕ → H} {J : E →ₗᵢ[ℝ] H} {x : E} {M : ℝ}

def Weak (J : E →ₗᵢ[ℝ] H) (u : ℕ → H) (x : E) : Prop :=
  ∀ v : E, Tendsto (fun n => ⟪J v, u n⟫) atTop (𝓝 ⟪v, x⟫)

theorem Weak.comp (hw : Weak J u x) {k : ℕ → ℕ} (hk : Tendsto k atTop atTop) :
    Weak J (u ∘ k) x :=
  fun v => (hw v).comp hk

theorem Weak.moving (hw : Weak J u x) (hb : ∀ n, ‖u n‖ ≤ M)
    {w : ℕ → H} {v : E} (ht : Tendsto w atTop (𝓝 (J v))) :
    Tendsto (fun n => ⟪w n, u n⟫) atTop (𝓝 ⟪v, x⟫) := by
  apply tendsto_of_tendsto_of_dist (hw v)
  have hh := (tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const M
  rw [zero_mul] at hh
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hh
  rw [dist_comm, Real.dist_eq, ← inner_sub_left]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hb n) (norm_nonneg _))

theorem Weak.mem {P : Submodule ℝ E} [P.HasOrthogonalProjection]
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    (hw : Weak J u x) (hb : ∀ n, ‖u n‖ ≤ M) (hl : ∀ n, u n ∈ Q n)
    (hg : GermLimit J P Q) : x ∈ P := by
  have h (v : E) : ⟪v, x⟫ = ⟪P.starProjection v, x⟫ := by
    have ht := hg (u := fun _ => J v) (x := v) tendsto_const_nhds
    exact tendsto_nhds_unique (hw v) ((hw.moving hb ht).congr fun n =>
      (sub_eq_zero.mp (by simpa only [inner_sub_left] using
        starProjection_inner_eq_zero (J v) (u n) (hl n))).symm)
  have he : x = P.starProjection x := by
    apply ext_inner_left ℝ
    intro v
    rw [h v, ← P.inner_starProjection_left_eq_right]
  exact he.symm ▸ P.starProjection_apply_mem x

/-- Weak sequential compactness in the bulk, from weak operator
compactness applied to a rank-one operator with fixed source. -/
theorem extract [TopologicalSpace.SeparableSpace E] [CompleteSpace E] [CompleteSpace H]
    (J : E →ₗᵢ[ℝ] H) (hb : ∀ n, ‖u n‖ ≤ M) :
    ∃ (s : ℕ → ℕ) (x : E), StrictMono s ∧ ‖x‖ ≤ M ∧ Weak J (u ∘ s) x := by
  rcases subsingleton_or_nontrivial E with h | h
  · refine ⟨id, 0, strictMono_id, (norm_zero.le.trans ((norm_nonneg _).trans (hb 0))), ?_⟩
    intro v
    simp [Subsingleton.elim v 0]
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  let e : E := ‖y‖⁻¹ • y
  have he : ‖e‖ = 1 := by
    rw [show e = _ from rfl, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]
  let T n := InnerProductSpace.rankOne ℝ (adjoint J.toContinuousLinearMap (u n)) e
  have hj : ‖J.toContinuousLinearMap‖ ≤ 1 :=
    opNorm_le_bound _ zero_le_one fun a => by rw [one_mul]; exact (J.norm_map a).le
  have ht (n : ℕ) : ‖T n‖ ≤ M := by
    rw [show T n = _ from rfl, InnerProductSpace.norm_rankOne, he, mul_one]
    refine ((adjoint J.toContinuousLinearMap).le_opNorm _).trans ?_
    rw [adjoint.norm_map]
    exact (mul_le_of_le_one_left (norm_nonneg _) hj).trans (hb n)
  obtain ⟨s, A, hs, ha, hv⟩ := exists_weak_subsequence ht
  refine ⟨s, A e, hs, (A.le_opNorm e).trans (by rwa [he, mul_one]), ?_⟩
  intro v
  simpa only [T, InnerProductSpace.rankOne_apply, real_inner_self_eq_norm_sq, he, one_pow,
    one_smul, adjoint_inner_right, Function.comp_apply] using! hv v e

end StressTensor.Kernel
end
