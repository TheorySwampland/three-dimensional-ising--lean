module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCurrent
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitCost
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Add the first moment of the edge current as a scalar coordinate.
Its jump at a vertex is the work of the nodal charge plus the energy
of the preceding edge. A packet balanced in both coordinates therefore
has nonnegative total longitudinal work. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p J : ℕ → E} {l : ℕ → ℝ} {n : ℕ} {s : ℝ}

def credit (p : ℕ → E) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else l (i-1)*‖p i-p (i-1)‖^2

def moment (p J : ℕ → E) (l : ℕ → ℝ) (i : ℕ) : ℝ :=
  ⟪J i,p i⟫ + credit p l i

omit [InnerProductSpace ℝ E] in
theorem credit_nonneg (p : ℕ → E) (hl : ∀ i, 0 ≤ l i) (i : ℕ) :
    0 ≤ credit p l i := by
  unfold credit
  split
  · exact le_rfl
  exact mul_nonneg (hl _) (sq_nonneg _)

theorem moment_sum (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) (k : ℕ) :
    (∑ i ∈ range (k+1), moment p J l i) = ⟪l k • (p (k+1)-p k),p k⟫ := by
  induction k with
  | zero =>
    rw [sum_range_one,moment,credit,ite_eq_left rfl,add_zero,← h,sum_range_one]
  | succ k ih =>
    have hh := h (k+1)
    rw [sum_range_succ,h] at hh
    rw [sum_range_succ,ih,moment,credit,ite_eq_right (Nat.succ_ne_zero k),Nat.succ_sub_one,
      ← hh,inner_add_left,← real_inner_self_eq_norm_sq,inner_sub_right,
      real_inner_smul_left,real_inner_smul_left]
    ring

abbrev MomentSpace (E : Type*) := WithLp 2 (E × ℝ)

def momentLift (p J : ℕ → E) (l : ℕ → ℝ) (s : ℝ) (i : ℕ) : MomentSpace E :=
  WithLp.toLp 2 (J i,s * moment p J l i)

theorem moment_first (w : Fin (n+1) → ℝ) :
    WithLp.fstₗ 2 ℝ E ℝ (net (fun i => momentLift p J l s i.val) w) =
      net (fun i => J i.val) w := by
  rw [← net_map]
  rfl

theorem moment_second (w : Fin (n+1) → ℝ) :
    WithLp.sndₗ 2 ℝ E ℝ (net (fun i => momentLift p J l s i.val) w) =
      s * ∑ i, w i * moment p J l i := by
  rw [← net_map,net,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  change w i * (s * moment p J l i) = _
  ring

theorem moment_balanced {w : Fin (n+1) → ℝ} (hs : s ≠ 0)
    (h : net (fun i : Fin (n+1) => momentLift p J l s i) w = 0) :
    net (fun i => J i.val) w = 0 ∧
    (∑ i, w i * ⟪J i,p i⟫) = -(∑ i, w i * credit p l i) := by
  constructor
  · rw [← moment_first (l := l) (s := s) (p := p),h,map_zero]
  have hm := moment_second (p := p) (J := J) (s := s) (l := l) w
  rw [h,map_zero] at hm
  have h₀ := (mul_eq_zero.mp hm.symm).resolve_left hs
  simp only [moment,mul_add,sum_add_distrib] at h₀
  exact eq_neg_of_add_eq_zero_left h₀

theorem moment_lift_sum (h : ∀ k, (∑ i ∈ range (k+1), J i) = l k • (p (k+1)-p k)) (k : ℕ) :
    (∑ i ∈ range (k+1), momentLift p J l s i) =
      WithLp.toLp 2 (l k • (p (k+1)-p k), s * ⟪l k • (p (k+1)-p k),p k⟫) := by
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ).injective
  rw [map_sum]
  apply Prod.ext
  · rw [Prod.fst_sum]
    exact h k
  rw [Prod.snd_sum,← moment_sum h,mul_sum]
  rfl

end UniqueCFT.Rigidity.Velocity.Circuit
end
