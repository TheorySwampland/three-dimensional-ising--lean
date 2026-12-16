module

public import UniqueCFT.Entropy.Kosaki.GermWitness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Scaling of the witness estimates. A uniform bound on local witnesses
may depend on the size of the projected input but not on the size of the
remote test used to identify its weak limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.LocalWitness

open Filter
open scoped Topology RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {J : E →ₗᵢ[ℝ] H}
    {Q : ℕ → Submodule ℝ H} [∀ n, (Q n).HasOrthogonalProjection]
    {N : Submodule ℝ E} {C : ℝ} {x a : E}

private theorem scaled_error {r w ε : ℝ} (h : |w| ≤ ε / (|r| + 1)) : |r * w| ≤ ε := by
  have he := (le_div_iff₀' (by positivity : 0 < |r| + 1)).mp h
  rw [abs_mul]
  linarith only [he, abs_nonneg w]

theorem smul_input (h : LocalWitness J Q N C x a) (r : ℝ) :
    LocalWitness J Q N (|r| * C) (r • x) a := by
  intro ε hε
  obtain ⟨u, hu, he⟩ := h (ε / (|r| + 1)) (by positivity)
  refine ⟨u, hu, ?_⟩
  filter_upwards [he] with n hn
  obtain ⟨b, hb, hc, hnear⟩ := hn
  refine ⟨r • b, N.smul_mem r hb, ?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left hc (abs_nonneg _)
  · rw [map_smul, map_smul, real_inner_smul_right, real_inner_smul_right, ← mul_sub]
    exact scaled_error hnear

theorem smul_test (h : LocalWitness J Q N C x a) (r : ℝ) :
    LocalWitness J Q N C x (r • a) := by
  intro ε hε
  obtain ⟨u, hu, he⟩ := h (ε / (|r| + 1)) (by positivity)
  refine ⟨fun n => r • u n, ?_, ?_⟩
  · rw [map_smul]
    exact hu.const_smul r
  · filter_upwards [he] with n hn
    obtain ⟨b, hb, hc, hnear⟩ := hn
    refine ⟨b, hb, hc, ?_⟩
    rw [real_inner_smul_left, real_inner_smul_left, ← mul_sub]
    exact scaled_error hnear

theorem of_normalized {K L : ℝ} (hK : 0 < K) (hL : 0 < L)
    (h : LocalWitness J Q N 1 (K⁻¹ • x) (L⁻¹ • a)) :
    LocalWitness J Q N K x a := by
  simpa only [abs_of_pos hK, mul_one, smul_inv_smul₀ hK.ne', smul_inv_smul₀ hL.ne'] using
    (h.smul_input K).smul_test L

end UniqueCFT.Entropy.Kosaki.LocalWitness
end
