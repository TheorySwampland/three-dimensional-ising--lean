module

public import UniqueCFT.Lattice.Strip.Window.Single.Reflected
public import UniqueCFT.Entropy.Kosaki.Extraction
public import Mathlib.Analysis.InnerProductSpace.LinearMap

/-! A bounded sequence of local spin representatives has a common weak
limit against all strongly sampled field vectors. The compactness step
takes place on the physical bulk field, so it requires no separability
hypothesis on the sampling space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open scoped Matrix Matrix.Norms.L2Operator

namespace Single

open UniqueCFT.Transfer (bulkMap Samples field_separable)
open Coupling (law)
open ContinuousLinearMap InnerProductSpace
open scoped RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

theorem weak (W : ℕ → SpinConfiguration → ℝ) (hm : ∀ n, Measurable (W n))
    {K : ℝ} (hb : ∀ n σ, |W n σ| ≤ K) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∃ v : Lp ℝ 2 μ.toMeasure,
      ∀ {G : ℕ → SpinConfiguration → ℝ} {u : Lp ℝ 2 μ.toMeasure}, Samples r G u →
      Tendsto (fun j => ∫ σ, W (k j) σ * G (k j) σ ∂ν.val.toMeasure) atTop (𝓝 ⟪v, u⟫) := by
  have := field_separable μ
  have hw (n) : MemLp (fun ω => W n (r.spin n ω)) 2 (law μ) :=
    MemLp.of_bound ((hm n).comp (r.measure n).measurable).aestronglyMeasurable K
      (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _ _)
  let w n := (hw n).toLp _
  let c := (memLp_const (μ := law μ) (p := 2) K).toLp _
  have he (n) : w n =ᵐ[law μ] fun ω => W n (r.spin n ω) := (hw n).coeFn_toLp
  have hw' (n) : ‖w n‖ ≤ ‖c‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he n, (memLp_const (μ := law μ) (p := 2) K).coeFn_toLp] with ω h h'
    change c ω = K at h'
    rw [h, h', Real.norm_eq_abs, Real.norm_eq_abs]
    exact (hb _ _).trans (le_abs_self K)
  let e := (one μ).val
  have he' : ⟪e, e⟫ = 1 := by
    rw [← (bulkMap μ).inner_map_map, L2.inner_def]
    refine Eq.trans (b := (∫ _ : Coupling.Space, (1 : ℝ) ∂law μ)) ?_ (by simp)
    apply integral_congr_ae
    filter_upwards [one_ae μ] with ω h
    change (bulkMap μ e) ω = 1 at h
    rw [h, Real.inner_apply, mul_one]
  let J := adjoint (bulkMap μ).toContinuousLinearMap
  let T n := J.comp (rankOne ℝ (w n) e)
  have hT (n) : ‖T n‖ ≤ ‖J‖ * (‖c‖ * ‖e‖) := by
    refine (opNorm_comp_le J _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [norm_rankOne]
    exact mul_le_mul_of_nonneg_right (hw' n) (norm_nonneg _)
  obtain ⟨k, A, hk, _, hA⟩ := exists_weak_subsequence hT
  refine ⟨k, hk, A e, ?_⟩
  rintro G u ⟨mg, g, hg, he''⟩
  have ht : Tendsto (fun j => ⟪w (k j), bulkMap μ u⟫) atTop (𝓝 ⟪A e, u⟫) := by
    have h := hA u e
    simp only [T, J, comp_apply, rankOne_apply, he', one_smul, adjoint_inner_right] at h
    rw [real_inner_comm]
    exact h.congr fun _ => real_inner_comm _ _
  have hs : Tendsto (fun j => ⟪w (k j), g (k j)⟫) atTop (𝓝 ⟪A e, u⟫) := by
    apply ht.congr_dist
    have hd := (tendsto_iff_dist_tendsto_zero.mp (hg.comp hk.tendsto_atTop)).const_mul ‖c‖
    rw [mul_zero] at hd
    refine squeeze_zero (fun _ => dist_nonneg) ?_ hd
    intro j
    simp only [Function.comp_apply, Real.dist_eq, ← inner_sub_right]
    rw [dist_comm, dist_eq_norm]
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hw' _) (norm_nonneg _))
  exact hs.congr fun j => inner_of_sample (r.measure _) (hm _) (mg _) (he _) (he'' _)


end Single

end UniqueCFT.StripWindow
end
