module

public import UniqueCFT.Entropy.Kosaki.Kaplansky.Clip
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Polynomial approximation of the graph projection.
A short explicit gradient step for the equation `(1 + a* a) y = x`
is a norm contraction. Its iterates show that the graph transform is
in the norm closure of the original unital real star algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki.Kaplansky

open Filter
open scoped Topology RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {S : StarSubalgebra ℝ (H →L[ℝ] H)} {a : H →L[ℝ] H}

theorem gram_positive (a : H →L[ℝ] H) (x : H) :
    ‖x‖ ^ 2 ≤ ⟪x, (1 + star a * a) x⟫ := by
  change _ ≤ ⟪x, x + star a (a x)⟫
  rw [inner_add_right, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem contraction_step (a : H →L[ℝ] H) :
    ∃ r : ℝ, ‖(1 : H →L[ℝ] H) - r • (1 + star a * a)‖ < 1 := by
  let L := 1 + star a * a
  obtain ⟨r, hr, hs⟩ := exists_pos_mul_lt zero_lt_one (‖L‖^2 + 1)
  have hsmall : r < 1 := by linarith only [hs, mul_nonneg (sq_nonneg ‖L‖) hr.le]
  have hc : 0 ≤ 1 - r / 2 := by linarith
  refine ⟨r, lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hc ?_) (by linarith)⟩
  intro x
  change ‖x - r • L x‖ ≤ _
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _))).mp
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hr.le]
  have he : ‖x‖ ^ 2 ≤ ⟪x, L x⟫ := gram_positive a x
  have h₁ := mul_le_mul_of_nonneg_left he hr.le
  have h₂ := sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.mpr
    (L.le_opNorm x)
  have h₃ : r * ‖L‖ ^ 2 ≤ 1 := by linarith only [hs, hr]
  have h₄ := mul_le_mul_of_nonneg_left h₂ (sq_nonneg r)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (mul_nonneg hr.le (sq_nonneg ‖x‖))
  linarith only [h₁, h₄, h₅, mul_nonneg (sq_nonneg r) (sq_nonneg ‖x‖)]

theorem gram_base (a : H →L[ℝ] H) : (1 + star a * a) * base a = 1 := by
  apply ContinuousLinearMap.ext
  exact normal a

theorem base_mem (ha : a ∈ S) : base a ∈ S.topologicalClosure := by
  obtain ⟨r, hr⟩ := contraction_step a
  let T := (1 : H →L[ℝ] H) - r • (1 + star a * a)
  have hT : T ∈ S :=
    sub_mem (one_mem S) (S.smul_mem (add_mem (one_mem S) (mul_mem (star_mem ha) ha)) _)
  have he : base a - T * base a = r • (1 : H →L[ℝ] H) := by
    unfold T
    rw [sub_mul, one_mul, smul_mul_assoc, gram_base, sub_sub_cancel]
  have hm (n : ℕ) : base a - T ^ n * base a ∈ S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_assoc, ← sub_add_sub_cancel (base a) (T * base a), he, ← mul_sub]
      exact add_mem (S.smul_mem (one_mem S) _) (mul_mem hT ih)
  have ht : Tendsto (fun n : ℕ => T ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hr
  have hb := (tendsto_const_nhds (x := base a)).sub (ht.mul_const (base a))
  rw [zero_mul, sub_zero] at hb
  exact mem_closure_of_tendsto hb (Eventually.of_forall hm)

theorem clip_mem (ha : a ∈ S) : clip a ∈ S.topologicalClosure :=
  mul_mem (S.le_topologicalClosure ha) (base_mem ha)

end UniqueCFT.Entropy.Kosaki.Kaplansky
end
