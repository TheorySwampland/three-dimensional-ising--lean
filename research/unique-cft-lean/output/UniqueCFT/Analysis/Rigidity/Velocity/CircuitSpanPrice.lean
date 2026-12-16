module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitLogPrice
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitGapTime
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Ring

/-! Each gap may be assigned its elapsed length as scale. The fee
then belongs only to interior sites. The formula does not require
the endpoints of a gap to be distinct points in the ambient space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E X : Type*} [NormedAddCommGroup E] [NormedAddCommGroup X]
    {n : ℕ} {s : Finset ℕ} {q : ℕ × ℕ} {u : ℝ → ℝ} {C ε : ℝ}

def clock (p : ℕ → E) (k : ℕ) := ∑ j ∈ range k, ‖p (j+1)-p j‖

theorem clock_duration (p : ℕ → E) (hq : q ∈ gaps s) :
    ‖chord (clock p) q‖ = duration p q := by
  have hh : chord (clock p) q = duration p q := by
    rw [duration,span,sum_Ico_eq_sub _ (mem_filter.mp hq).2.1.le]
    rfl
  rw [hh,norm_eq_abs,abs_of_nonneg (duration_nonneg _ _)]

theorem prevLog_clock (p : ℕ → E) (hq : q ∈ gaps s) :
    prevLog (clock p) s q.2 = log (duration p q) := by
  rw [prevLog_eq _ hq,clock_duration p hq]

theorem nextLog_clock (p : ℕ → E) (hq : q ∈ gaps s) :
    nextLog (clock p) s q.1 = log (duration p q) := by
  rw [nextLog_eq _ hq,clock_duration p hq]

def timePrice (v : ℕ → X) (s : Finset ℕ) (ρ : ℕ → ℝ) :=
  ∑ i ∈ bendSites s, |ρ i| * |prevLog v s i - nextLog v s i|

theorem timePrice_nonneg (v : ℕ → X) (s : Finset ℕ) (ρ : ℕ → ℝ) :
    0 ≤ timePrice v s ρ :=
  sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

private theorem rate_loss (hu : Blend u C ε) (x y : ℝ) :
    |u x-u y| ≤ ε*|x-y| := by
  rcases le_total x y with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hu.anti h)),abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
    exact hu.drop _ _ h
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (hu.anti h)),
    abs_of_nonneg (sub_nonneg.mpr h)]
  exact hu.drop _ _ h

theorem timePrice_bounds (hu : Blend u C ε) (v : ℕ → X) (s : Finset ℕ) (ρ : ℕ → ℝ) :
    ∃ h : ℕ → ℝ, (∀ i, 0 ≤ h i) ∧
      (∑ q ∈ gaps s, turnover ρ h (fun j => u (log ‖chord v j‖) - 1) q) ≤
        ε * timePrice v s ρ := by
  let t := (gaps s).image Prod.snd
  let H := fun i => if i ∈ t then prevLog v s i else nextLog v s i
  let h := fun i => u (H i) - 1
  let f := fun i => |ρ i| * |prevLog v s i - nextLog v s i|
  refine ⟨h,fun i => sub_nonneg.mpr (hu.bounds (H i)).1,?_⟩
  have he (q : ℕ × ℕ) (hq : q ∈ gaps s) :
      turnover ρ h (fun j => u (log ‖chord v j‖)-1) q ≤
        ε * (if q.1 ∈ t then f q.1 else 0) := by
    have hh : H q.2 = log ‖chord v q‖ := by
      rw [show H q.2 = prevLog v s q.2 from ite_eq_left (mem_image_of_mem Prod.snd hq)]
      exact prevLog_eq v hq
    simp only [turnover,h,hh,sub_sub_sub_cancel_right,sub_self,zero_mul,abs_zero,add_zero]
    by_cases hi : q.1 ∈ t
    · rw [ite_eq_left hi,show H q.1 = prevLog v s q.1 from ite_eq_left hi,
        ←nextLog_eq v hq,abs_mul]
      unfold f
      rw [mul_left_comm ε,mul_comm _ |ρ q.1|]
      exact mul_le_mul_of_nonneg_left (rate_loss hu _ _) (abs_nonneg _)
    rw [ite_eq_right hi,show H q.1 = nextLog v s q.1 from ite_eq_right hi,
      nextLog_eq v hq,sub_self,zero_mul,abs_zero,mul_zero]
  have hx : bendSites s = ((gaps s).image Prod.fst).filter (· ∈ t) := by
    ext
    rw [bendSites,mem_inter,mem_filter]
  refine (sum_le_sum he).trans_eq ?_
  rw [←mul_sum,timePrice,hx,sum_filter,sum_image (gap_fst_injective s)]

variable [InnerProductSpace ℝ E]

def spanPrice (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ) :=
  timePrice (clock p) (sites Fin.val w) (residual p Fin.val J w α)

theorem spanPrice_nonneg (p : ℕ → E) (J : Fin (n+1) → E) (w α : Fin (n+1) → ℝ) :
    0 ≤ spanPrice p J w α := timePrice_nonneg _ _ _

end UniqueCFT.Rigidity.Velocity.Circuit
end
