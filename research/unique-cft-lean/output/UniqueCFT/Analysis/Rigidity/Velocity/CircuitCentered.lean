module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitMomentBound
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitResidual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Centering a first moment does not change its residual. On a ball
the two components of the lifted flow control the ordinary flow and
the residual in units of the radius. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {p J : ℕ → E} {l : ℕ → ℝ} {s : ℝ} {o : E} {w : Fin (n+1) → ℝ}

omit [InnerProductSpace ℝ E] in
theorem credit_center (p : ℕ → E) (o : E) (l : ℕ → ℝ) (k : ℕ) :
    credit (fun i => p i-o) l k = credit p l k := by
  simp only [credit,sub_sub_sub_cancel_right]

theorem centered_balanced (hs : s ≠ 0)
    (h : net (fun i : Fin (n+1) => momentLift (fun k => p k-o) J l s i) w = 0) :
    net (fun i => J i.val) w = 0 ∧
      (∑ i, w i * ⟪J i.val,p i.val⟫) = -(∑ i, w i * credit p l i.val) := by
  obtain ⟨hJ,hg⟩ := moment_balanced (p := fun k => p k-o) (J := J) (l := l) hs h
  have he : (∑ i, w i * ⟪J i.val,o⟫) = 0 := by
    simpa only [net,sum_inner,real_inner_smul_left,inner_zero_left] using
      congrArg (fun x => ⟪x,o⟫) hJ
  refine ⟨hJ,?_⟩
  simpa only [inner_sub_right,mul_sub,sum_sub_distrib,he,sub_zero,credit_center] using hg

theorem centered_second (s : ℝ) (p J : ℕ → E) (o : E) (l : ℕ → ℝ)
    (w : Fin (n+1) → ℝ) (k : ℕ) :
    s * residual p Fin.val (fun i => J i.val) w (fun i => credit p l i.val) k =
      WithLp.sndₗ 2 ℝ E ℝ (flow Fin.val
        (fun i => momentLift (fun t => p t-o) J l s i.val) w k) -
      s * ⟪flow Fin.val (fun i => J i.val) w k,p k-o⟫ := by
  rw [←flow_map,residual,flow,flow,sum_inner,mul_sum,mul_sum,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ≤ k
  · rw [ite_eq_left hi,ite_eq_left hi,ite_eq_left hi,real_inner_smul_left]
    change s * (w i * (credit p l i.val - ⟪J i.val,p k-p i.val⟫)) =
      w i * (s * moment (fun t => p t-o) J l i.val) - _
    simp only [moment,credit_center,inner_sub_right]
    ring
  rw [ite_eq_right hi,ite_eq_right hi,ite_eq_right hi,inner_zero_left,mul_zero,
    sub_zero]

theorem centered_bound (w : Fin (n+1) → ℝ) (J : ℕ → E) (l : ℕ → ℝ) (k : ℕ)
    (hs : 0 ≤ s) (hp : s*‖p k-o‖ ≤ 1) :
    ‖flow Fin.val (fun i => J i.val) w k‖ +
      s * |residual p Fin.val (fun i => J i.val) w (fun i => credit p l i.val) k| ≤
    3 * ‖flow Fin.val (fun i => momentLift (fun t => p t-o) J l s i.val) w k‖ := by
  let X := flow Fin.val (fun i => momentLift (fun t => p t-o) J l s i.val) w k
  let U := flow Fin.val (fun i => J i.val) w k
  have hu : ‖U‖ ≤ ‖X‖ := by
    have he : WithLp.fstₗ 2 ℝ E ℝ X = U := by unfold X; rw [←flow_map]; rfl
    rw [←he]
    exact WithLp.norm_fst_le E X
  have hy : |WithLp.sndₗ 2 ℝ E ℝ X| ≤ ‖X‖ := by
    rw [←Real.norm_eq_abs]
    exact WithLp.norm_snd_le E X
  have hv : |s * ⟪U,p k-o⟫| ≤ ‖X‖ := by
    rw [abs_mul,abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hs).trans ?_
    rw [mul_left_comm]
    exact (mul_le_of_le_one_right (norm_nonneg U) hp).trans hu
  rw [←abs_of_nonneg hs,←abs_mul,centered_second s p J o,abs_of_nonneg hs]
  refine (add_le_add hu ((abs_sub _ _).trans (add_le_add hy hv))).trans ?_
  change ‖X‖+(‖X‖+‖X‖) ≤ 3*‖X‖
  linarith

end UniqueCFT.Rigidity.Velocity.Circuit
end
