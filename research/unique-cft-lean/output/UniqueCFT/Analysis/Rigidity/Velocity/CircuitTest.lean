module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSample
import Mathlib.Tactic.Ring

/-! Admissible velocities test the radial part and the defect on
the occupied vertices. Outside the support there is no vertex term. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

theorem card_sites_le {ι : Type*} [Fintype ι] (z : ι → ℕ) (w : ι → ℝ) :
    (sites z w).card ≤ size w := card_image_le

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {p V : ℕ → E} {l b a : ℕ → ℝ}
    {n : ℕ} {w : Fin (n+1) → ℝ} {C : ℝ}

theorem packet_vertex (hw : ∀ i, 0 ≤ w i) (hb : ∀ i, 0 ≤ b i) (ha : ∀ i, 0 ≤ a i)
    (_hC : 1 ≤ C) (hV : ∀ k ∈ sites Fin.val w, V k ∈ body F C (p k)) :
    (∑ i : Fin (n+1), w i * (a i * ‖p i‖^2)) -
      C * (∑ i : Fin (n+1), w i * (‖p i‖ * ‖force F p l b a i‖)) ≤
      ∑ i : Fin (n+1), ⟪w i • current F p l b a i, V i⟫ := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : w i = 0
  · simp [hi]
  obtain ⟨hv,hp,hf⟩ := hV i (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩)
  rw [real_inner_smul_left,current,inner_sub_left,inner_add_left,real_inner_smul_left,
    real_inner_smul_left,inner_gradient_left,mul_left_comm C (w i),← mul_sub]
  refine mul_le_mul_of_nonneg_left (sub_le_sub
    ((mul_le_mul_of_nonneg_left hp (ha i)).trans
      (le_add_of_nonneg_left (mul_nonneg (hb i) hf))) ?_) (hw i)
  exact ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))).trans_eq (by ring)

end UniqueCFT.Rigidity.Velocity.Circuit
end
