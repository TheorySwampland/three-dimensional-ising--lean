module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapError
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSpan
public import UniqueCFT.Analysis.Rigidity.Velocity.RateRay
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-! Replace each chord scale by the elapsed length of its path
interval. Logarithmic variation pays for this substitution even
when the chord is zero or much shorter than the interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical RealInnerProductSpace

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} {J : Fin (n+1) → E} {w : Fin (n+1) → ℝ}
    {u : ℝ → ℝ} {C ε : ℝ}

def duration (p : ℕ → E) (q : ℕ × ℕ) :=
  span (fun k => ‖p (k+1)-p k‖) q.1 q.2

def charge (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) (k : ℕ × ℕ → ℝ) :=
  ∑ q ∈ gaps (sites Fin.val w), k q * ⟪flow Fin.val J w q.1,chord p q⟫

omit [InnerProductSpace ℝ E] in
theorem duration_nonneg (p : ℕ → E) (q : ℕ × ℕ) : 0 ≤ duration p q :=
  sum_nonneg (s := Ico q.1 q.2) fun k _ => norm_nonneg (p (k+1)-p k)

omit [InnerProductSpace ℝ E] in
theorem duration_chord (p : ℕ → E) {q : ℕ × ℕ} (hq : q.1 ≤ q.2) :
    ‖chord p q‖ ≤ duration p q := by
  have he : ∑ k ∈ Ico q.1 q.2, (p (k+1)-p k) = chord p q := by
    rw [sum_Ico_eq_sub _ hq,sum_range_sub p,sum_range_sub p,chord]
    abel
  rw [←he]
  exact norm_sum_le _ _

theorem duration_cost (h : net J w = 0) (p : ℕ → E) :
    (∑ q ∈ gaps (sites Fin.val w), duration p q * ‖flow Fin.val J w q.1‖) =
    cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w := by
  simp only [duration,span,sum_mul]
  exact gap_telescope (fun i => Nat.le_of_lt_succ i.isLt) h
    (fun k x => ‖p (k+1)-p k‖ * ‖x‖) (by simp)

theorem gap_size (z : ι → ℕ) (w : ι → ℝ) : (gaps (sites z w)).card ≤ size w := by
  refine le_trans ?_ (show (sites z w).card ≤ size w from card_image_le)
  refine card_le_card_of_injOn Prod.fst
    (fun q hq => (mem_product.mp (mem_filter.mp hq).1).1) ?_
  intro q hq r hr he
  exact gap_unique hq hr (mem_Ico.mpr ⟨le_rfl,(mem_filter.mp hq).2.1⟩)
    (mem_Ico.mpr ⟨he.ge,he.trans_lt (mem_filter.mp hr).2.1⟩)

theorem gap_time (h : net J w = 0) (hU : Blend u C ε) (he : 0 ≤ ε) (p : ℕ → E) :
    |charge p J w (fun q => u (Real.log ‖chord p q‖)) -
      charge p J w (fun q => u (Real.log (duration p q)))| ≤
        ε * cost (fun k => ‖p (k+1)-p k‖) n Fin.val J w := by
  rw [charge,charge,←sum_sub_distrib,←duration_cost h p,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  have hr := duration_chord p (mem_filter.mp hq).2.1.le
  have hu := hU.log_drop he (norm_nonneg _) hr
  rw [← sub_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)).trans ?_
  rw [mul_comm ‖flow Fin.val J w q.1‖,←mul_assoc,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (hu.trans
    (mul_le_mul_of_nonneg_left (sub_le_self _ (norm_nonneg _)) he)) (norm_nonneg _)

end UniqueCFT.Rigidity.Velocity.Circuit
end
