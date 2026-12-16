module

public import UniqueCFT.Entropy.Transfer.Representation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Directional pairings from moving local vectors
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Transfer

open Filter
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {N : Submodule ℝ E} {v x : E} {K L : ℝ}

def Direction (N : Submodule ℝ E) (K : ℝ) (v x : E) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ b ∈ N, ‖b‖ ≤ K ∧ |⟪v,x⟫ - ⟪b,x⟫| ≤ ε

theorem Direction.of_normalized (hk : 0 < K) (hl : 0 < L)
    (h : Direction N 1 (K⁻¹ • v) (L⁻¹ • x)) : Direction N K v x := by
  intro ε he
  obtain ⟨b, hb, hn, ht⟩ := h (ε / (K*L)) (by positivity)
  refine ⟨K • b, N.smul_mem _ hb, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
    exact mul_le_of_le_one_right hk.le hn
  rw [le_div_iff₀' (by positivity), ← abs_of_pos (mul_pos hk hl), ← abs_mul] at ht
  rw [real_inner_smul_left]
  convert ht using 2
  rw [real_inner_smul_left, real_inner_smul_right, real_inner_smul_right]
  field_simp

theorem Direction.moving_unit {J : E →ₗᵢ[ℝ] H} {u : ℕ → H}
    (hu : Tendsto u atTop (𝓝 (J x)))
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ∃ b ∈ N, ‖b‖ ≤ 1 ∧ |⟪v,x⟫ - ⟪J b,u n⟫| ≤ δ) : Direction N 1 v x := by
  intro ε he
  obtain ⟨n, ⟨b, hb, hn, ht⟩, hd⟩ := ((h _ (half_pos he)).and
    (Metric.tendsto_nhds.mp hu _ (half_pos he))).exists
  refine ⟨b, hb, hn, (abs_sub_le _ ⟪J b, u n⟫ _).trans ?_⟩
  have hf : |⟪J b,u n⟫ - ⟪b,x⟫| ≤ ε / 2 := by
    rw [← J.inner_map_map b x, ← inner_sub_right]
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [J.norm_map, ← dist_eq_norm]
    exact (mul_le_of_le_one_left dist_nonneg hn).trans hd.le
  exact (add_le_add ht hf).trans_eq (add_halves ε)

end UniqueCFT.Entropy.Transfer
end
