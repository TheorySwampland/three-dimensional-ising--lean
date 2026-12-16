module

public import UniqueCFT.Analysis.Rigidity.Velocity.MildDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Normalize the radial energy at a dual obstruction. Thus all edge
energies have a common budget and raising the speed budget forces the
weighted defect to tend to zero. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S : Set E} {C : ℝ} {F : E → ℝ}

theorem force_scale (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) (c : ℝ) (i : ℕ) :
    force F p (c • l) (c • b) (c • a) i = c • force F p l b a i := by
  by_cases h : i = 0 <;>
    simp only [force,h,↓reduceIte,Pi.smul_apply,smul_eq_mul,mul_smul,smul_add,smul_sub,smul_zero]

theorem defect_scale (F : E → ℝ) (p : ℕ → E) (l b a : ℕ → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (n : ℕ) :
    defect F p (c • l) (c • b) (c • a) n = c * defect F p l b a n := by
  rw [defect,defect,mul_sum]
  exact sum_congr rfl fun i _ => by rw [force_scale,norm_smul_of_nonneg hc,mul_left_comm]

theorem mild_unit (hC : 0 ≤ C) (h : ¬Chain.MildSpeed S F C) :
    ∃ (n : ℕ) (p : ℕ → E) (l b a : ℕ → ℝ), (∀ i ≤ n, p i ∈ S) ∧
      (∀ i, 0 ≤ l i) ∧ (∀ i, n ≤ i → l i = 0) ∧
      (∀ i, 0 ≤ b i) ∧ (∀ i, 0 ≤ a i) ∧
      (∑ i ∈ range (n+1), a i * ‖p i‖^2) = 1 ∧
      C * defect F p l b a n + (∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2)/4 < 1/2 := by
  obtain ⟨n,p,l,b,a,hp,hℓ,hl,hb,ha,he⟩ := mild_dual hC h
  let A := ∑ i ∈ range (n+1), a i * ‖p i‖^2
  have hx : 0 ≤ ∑ i ∈ range n, l i * ‖p (i+1)-p i‖^2 :=
    sum_nonneg fun i _ => mul_nonneg (hℓ i) (sq_nonneg _)
  have hA : 0 < A := by
    unfold A
    linarith only [he,hx,mul_nonneg hC (defect_nonneg (F := F) (p := p) (l := l)
      (b := b) (a := a) (n := n))]
  have hc := inv_pos.mpr hA
  refine ⟨n,p,A⁻¹ • l,A⁻¹ • b,A⁻¹ • a,hp,
    fun i => mul_nonneg hc.le (hℓ i),?_,fun i => mul_nonneg hc.le (hb i),
    fun i => mul_nonneg hc.le (ha i),?_,?_⟩
  · intro i hi
    simp only [Pi.smul_apply,hl i hi,smul_zero]
  · simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
    exact inv_mul_cancel₀ hA.ne'
  rw [defect_scale F p l b a hc.le n]
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,← mul_sum]
  rw [mul_left_comm C, mul_div_assoc,← mul_add]
  exact (mul_lt_mul_of_pos_left he hc).trans_eq (by
    change A⁻¹ * (A / 2) = _
    rw [← mul_div_assoc,inv_mul_cancel₀ hA.ne'])

end UniqueCFT.Rigidity.Velocity
end
