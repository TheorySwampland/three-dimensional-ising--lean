module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSegment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-! Subtracting the affine interpolation in resistance time converts
the internal charge work into the exact excess of the Dirichlet
energy over its endpoint minimum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {a b : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem inc_sum {X : Type*} [AddCommGroup X] (x : ℕ → X) (hab : a ≤ b) :
    ∑ i ∈ Ico a b, (x (i+1)-x i) = x b-x a := by
  rw [sum_Ico_eq_sub _ hab,sum_range_sub x,sum_range_sub x]
  abel

private theorem internal_work (u δ : ℕ → E) (hab : a < b) (ha : δ a = 0) (hb : δ b = 0) :
    -(∑ i ∈ Ioo a b, ⟪u i-u (i-1),δ i⟫) =
      ∑ i ∈ Ico a b, ⟪u i,δ (i+1)-δ i⟫ := by
  let v := fun i => ⟪u (i-1),δ i⟫
  have ht (i : ℕ) : ⟪u i-u (i-1),δ i⟫ + ⟪u i,δ (i+1)-δ i⟫ = v (i+1)-v i := by
    simp only [inner_sub_right,inner_sub_left,v,Nat.succ_sub_one]
    abel
  have he := sum_congr (s₁ := Ico a b) rfl (fun i _ => ht i)
  rw [sum_add_distrib,inc_sum v hab.le] at he
  have hk : (∑ i ∈ Ico a b, ⟪u i-u (i-1),δ i⟫) =
      ∑ i ∈ Ioo a b, ⟪u i-u (i-1),δ i⟫ := by
    rw [show Ico a b = insert a (Ioo a b) by ext; simp only [mem_Ico,mem_insert,mem_Ioo]; omega,
      sum_insert (by simp),ha,inner_zero_right,zero_add]
  simp only [hk,v,hb,ha,inner_zero_right,sub_zero] at he
  exact neg_eq_of_add_eq_zero_right he

theorem average_balance (p : ℕ → E) (l τ : ℕ → ℝ) (hab : a < b)
    (hl : ∀ k ∈ Ico a b, 0 < l k)
    (ht : ∀ k ∈ Ico a b, l k * (τ (k+1)-τ k) = 1) :
    let W := (τ b-τ a)⁻¹ • (p b-p a)
    let δ := fun i => p i - (p a + (τ i-τ a) • W)
    let q := fun i => l i • (p (i+1)-p i) - l (i-1) • (p i-p (i-1))
    (-(∑ i ∈ Ioo a b, ⟪q i,δ i⟫) =
      (∑ i ∈ Ico a b, l i * ‖p (i+1)-p i‖^2) - (τ b-τ a)⁻¹ * ‖p b-p a‖^2) ∧
      0 ≤ -(∑ i ∈ Ioo a b, ⟪q i,δ i⟫) := by
  intro W δ q
  have hτ : 0 < τ b-τ a := by
    rw [← inc_sum τ hab.le]
    refine sum_pos (fun k hk => ?_) (nonempty_Ico.mpr hab)
    exact pos_of_mul_pos_right ((ht k hk).symm ▸ zero_lt_one) (hl k hk).le
  have ha : δ a = 0 := by simp [δ]
  have hb : δ b = 0 := by
    rw [show δ b = p b - (p a + (τ b-τ a) • ((τ b-τ a)⁻¹ • (p b-p a))) from rfl,
      smul_inv_smul₀ hτ.ne',add_sub_cancel,sub_self]
  let u := fun i => l i • (p (i+1)-p i)
  have hq (i) (hi : i ∈ Ioo a b) : q i = u i-u (i-1) := by
    unfold q u
    rw [Nat.sub_add_cancel (by have := (mem_Ioo.mp hi).1; omega)]
  have hd (i) : δ (i+1)-δ i = (p (i+1)-p i)-(τ (i+1)-τ i) • W := by
    simp only [δ]
    module
  have hw : (∑ i ∈ Ioo a b, ⟪q i,δ i⟫) = ∑ i ∈ Ioo a b, ⟪u i-u (i-1),δ i⟫ :=
    sum_congr rfl fun i hi => congrArg (fun z => ⟪z,δ i⟫) (hq i hi)
  rw [hw,internal_work u δ hab ha hb]
  constructor
  · have he (i) (hi : i ∈ Ico a b) :
        ⟪u i,δ (i+1)-δ i⟫ = l i * ‖p (i+1)-p i‖^2 - ⟪p (i+1)-p i,W⟫ := by
      rw [hd,inner_sub_right]
      unfold u
      rw [real_inner_smul_left,real_inner_self_eq_norm_sq,real_inner_smul_left,
        real_inner_smul_right,← mul_assoc,ht i hi,one_mul]
    rw [sum_congr rfl he,sum_sub_distrib,← sum_inner,inc_sum p hab.le]
    unfold W
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq]
  have hu (i) (hi : i ∈ Ico a b) : u i = l i • (δ (i+1)-δ i) + W := by
    rw [hd,smul_sub,smul_smul,ht i hi,one_smul,sub_add_cancel]
  have he (i) (hi : i ∈ Ico a b) : ⟪u i,δ (i+1)-δ i⟫ =
      l i * ‖δ (i+1)-δ i‖^2 + ⟪W,δ (i+1)-δ i⟫ := by
    rw [hu i hi,inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
  rw [sum_congr rfl he,sum_add_distrib,← inner_sum,inc_sum δ hab.le,ha,hb,
    sub_zero,inner_zero_right,add_zero]
  exact sum_nonneg fun i hi => mul_nonneg (hl i hi).le (sq_nonneg _)

end UniqueCFT.Rigidity.Velocity.Circuit
end
