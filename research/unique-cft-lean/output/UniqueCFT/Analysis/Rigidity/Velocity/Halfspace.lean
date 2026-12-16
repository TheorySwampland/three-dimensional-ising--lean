module

public import UniqueCFT.Analysis.Rigidity.Velocity.Force
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Monotone vector fields test the external force of any finite
path. A scalar monotone function on a projected line gives an
explicit family of such tests, including discontinuous thresholds. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (F : E → ℝ) (p : ℕ → E) (b a : ℕ → ℝ) {l : ℕ → ℝ} {n : ℕ}
    (hl : l n = 0) {e : E}

include hl in
theorem test_eq (V : ℕ → E) :
    (∑ i ∈ range n, l i * ⟪p (i+1)-p i,V (i+1)-V i⟫) +
    (∑ i ∈ range (n+1), ⟪b i • gradient F (p i) + a i • p i,V i⟫) =
    ∑ i ∈ range (n+1), ⟪force F p l b a i,V i⟫ := by
  simp only [force_sum F p b a hl V,inner_add_left,real_inner_smul_left,inner_gradient_left,
    sum_add_distrib,add_assoc]

include hl in
theorem test_mono (hℓ : ∀ i, 0 ≤ l i) (V : ℕ → E)
    (hm : ∀ i < n, 0 ≤ ⟪p (i+1)-p i,V (i+1)-V i⟫) :
    (∑ i ∈ range (n+1), ⟪b i • gradient F (p i) + a i • p i,V i⟫) ≤
    ∑ i ∈ range (n+1), ‖force F p l b a i‖ * ‖V i‖ := by
  refine le_trans ?_ (sum_le_sum fun i _ => real_inner_le_norm (force F p l b a i) (V i))
  rw [← test_eq F p b a hl V]
  exact le_add_of_nonneg_left (sum_nonneg fun i hi => mul_nonneg (hℓ i) (hm i (mem_range.mp hi)))

omit [FiniteDimensional ℝ E] in
theorem projection_mono {φ : ℝ → ℝ} (hφ : Monotone φ) (t : ℝ) (x y e : E) :
    0 ≤ ⟪y-x,φ (⟪e,y⟫-t) • e - φ (⟪e,x⟫-t) • e⟫ := by
  rw [← sub_smul,real_inner_smul_right,real_inner_comm e,inner_sub_right]
  rcases le_total ⟪e,x⟫ ⟪e,y⟫ with h|h
  · exact mul_nonneg (sub_nonneg.mpr (hφ (sub_le_sub_right h t))) (sub_nonneg.mpr h)
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hφ (sub_le_sub_right h t)))
    (sub_nonpos.mpr h)

include hl in
theorem test_le (hℓ : ∀ i, 0 ≤ l i) (he : ‖e‖ = 1) {φ : ℝ → ℝ} (hφ : Monotone φ) (t : ℝ) :
    (∑ i ∈ range (n+1), ⟪e,b i • gradient F (p i) + a i • p i⟫ * φ (⟪e,p i⟫-t)) ≤
    ∑ i ∈ range (n+1), ‖force F p l b a i‖ * |φ (⟪e,p i⟫-t)| := by
  have h := test_mono F p b a hl hℓ (fun i => φ (⟪e,p i⟫-t) • e)
    (fun _ _ => projection_mono hφ t _ _ _)
  simp only [norm_smul,Real.norm_eq_abs,he,mul_one] at h
  refine le_trans (le_of_eq (sum_congr rfl fun i _ => ?_)) h
  rw [real_inner_smul_right,real_inner_comm e,mul_comm]

include hl in
theorem test_linear (he : ‖e‖ = 1) :
    ((∑ i ∈ range n, l i * ⟪p (i+1)-p i,e⟫^2) +
      (∑ i ∈ range (n+1), a i * ⟪p i,e⟫^2)) +
      (∑ i ∈ range (n+1), b i * ⟪gradient F (p i),e⟫ * ⟪p i,e⟫) ≤
    ∑ i ∈ range (n+1), ‖p i‖ * ‖force F p l b a i‖ := by
  let V := fun i => ⟪p i,e⟫ • e
  have hV (i : ℕ) : ‖V i‖ ≤ ‖p i‖ := by
    rw [show V i = ⟪p i,e⟫ • e from rfl,norm_smul,Real.norm_eq_abs,he,mul_one]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he,mul_one])
  have h := sum_le_sum (s := range (n+1)) fun i _ =>
    (real_inner_le_norm (force F p l b a i) (V i)).trans
      ((mul_le_mul_of_nonneg_left (hV i) (norm_nonneg _)).trans_eq (mul_comm _ _))
  rw [← test_eq F p b a hl] at h
  simp only [V,← sub_smul,real_inner_smul_right,← inner_sub_left,
    inner_add_left,real_inner_smul_left,sum_add_distrib] at h
  rw [add_right_comm,add_assoc]
  refine le_trans (le_of_eq ?_) h
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  exact congrArg₂ (· + ·) (sum_congr rfl fun i _ => by ring) (sum_congr rfl fun i _ => by ring)

end UniqueCFT.Rigidity.Velocity
end
