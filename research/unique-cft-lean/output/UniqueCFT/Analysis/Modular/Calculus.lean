module

public import UniqueCFT.Analysis.Modular.Cut
public import UniqueCFT.Analysis.Modular.Positive

/-! The high and low frequency windows of the modular transform.
The two edges are exchanged by passage to the symplectic complement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open ClosedSubmodule
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (S : StandardSubspace E)

/-- Negative modular frequencies. -/
def minus (n : ℕ) : E →L[ℂ] E := cfc (edge n) (transform S)

/-- Positive modular frequencies. -/
def plus (n : ℕ) : E →L[ℂ] E := minus S.symplComp n

/-- Low modular frequencies. -/
def low (n : ℕ) : E →L[ℂ] E := cfc (middle n) (transform S)

theorem plus_eq (n : ℕ) : plus S n = cfc (fun s => edge n (1 - s)) (transform S) := by
  have h := transform_selfAdjoint S
  have hc : cfc (fun s : ℝ => 1 - s) (transform S) = transform S.symplComp := by
    change cfc (fun s => (1 : ℝ → ℝ) s - id s) (transform S) = _
    rw [cfc_sub (1 : ℝ → ℝ) id, cfc_one ℝ _ h, cfc_id ℝ _ h, transform_one_sub]
  exact ((cfc_comp (edge n) (fun s : ℝ => 1 - s) (transform S) h
    (edge_continuous n).continuousOn).trans (by rw [hc]; rfl)).symm

theorem low_eq (n : ℕ) : low S n = 1 - (minus S n + plus S n) := by
  have h := transform_selfAdjoint S
  rw [plus_eq, minus, low, ← cfc_add _ _ _ (edge_continuous n).continuousOn
    (by fun_prop), ← cfc_one ℝ _ h, ← cfc_sub _ _ _ (by fun_prop) (by fun_prop)]
  rfl

theorem high_eq (n : ℕ) (x : E) : x - low S n x = plus S n x + minus S n x := by
  rw [low_eq, sub_apply, one_apply_eq_self, sub_sub_cancel,
    add_apply, add_comm]

theorem low_nested (n : ℕ) (x : E) : low S (n+1) (low S n x) = low S n x := by
  rw [← mul_apply_eq_comp, low, low, ← cfc_mul _ _ _
    (middle_continuous _).continuousOn (middle_continuous _).continuousOn]
  exact DFunLike.congr_fun (cfc_congr fun s _ => middle_next n s) x

theorem minus_bound (n : ℕ) (x : E) : ‖minus S n x‖ ≤ ‖x‖ := by
  have hb : ‖minus S n‖ ≤ 1 := by
    apply norm_cfc_le zero_le_one
    intro s _
    rw [Real.norm_of_nonneg (edge_mem n s).1]
    exact (edge_mem n s).2
  exact ((minus S n).le_of_opNorm_le hb x).trans_eq (one_mul _)

theorem plus_bound (n : ℕ) (x : E) : ‖plus S n x‖ ≤ ‖x‖ := minus_bound S.symplComp n x

theorem high_bound (n : ℕ) (x : E) : ‖x - low S n x‖ ≤ ‖x‖ := by
  have hb : ‖1 - low S n‖ ≤ 1 := by
    rw [low, ← cfc_one ℝ _ (transform_selfAdjoint S),
      ← cfc_sub _ _ _ (by fun_prop) (middle_continuous _).continuousOn]
    apply norm_cfc_le zero_le_one
    intro s _
    change ‖1 - middle n s‖ ≤ 1
    rw [Real.norm_of_nonneg (sub_nonneg.mpr (middle_mem n s).2)]
    exact sub_le_self _ (middle_mem n s).1
  exact ((1 - low S n).le_of_opNorm_le hb x).trans_eq (one_mul _)

theorem cfc_real_symm (f : ℝ → ℝ) (x y : E) :
    ⟪cfc f (transform S) x, y⟫_ℝ = ⟪x, cfc f (transform S) y⟫_ℝ := by
  have ha : IsSelfAdjoint (cfc f (transform S)) := (cfc_star f _).symm
  exact congrArg Complex.re
    ((ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp ha).apply_clm x y)

end UniqueCFT.Modular
end
