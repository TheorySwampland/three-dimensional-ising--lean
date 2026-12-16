module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitOctave
public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSmoothSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A dyadic formula for the work with the logarithmic weight,
with a bounded error on replacing elapsed lengths by chord lengths.
Smoothing each scale has a second, uniformly bounded cost. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset Real
open scoped Classical RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n k : ℕ} {B : ℝ} {p : ℕ → E} {J : Fin (n+1) → E}
    {w : Fin (n+1) → ℝ} {u : ι → Fin (n+1) → ℝ}

def logWork (R : ℝ) (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ) :=
  charge p J w (fun q => log R - log ‖chord p q‖)

theorem count_work (p : ℕ → E) (J : Fin (n+1) → E) (w : Fin (n+1) → ℝ)
    (B : ℝ) (k : ℕ) :
    (∑ t ∈ range k, shortWork (level B t) p p J w) =
      charge p J w (fun q => countBelow B k (duration p q)) := by
  simp only [shortWork,sum_filter,charge,countBelow,sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]

theorem octave_error (hw : net J w = 0) (hb : 0 < B)
    (hd : ∀ q ∈ gaps (sites Fin.val w), 0 < duration p q → B ≤ duration p q)
    (he : ∀ q ∈ gaps (sites Fin.val w), ‖chord p q‖ ≤ level B k) :
    |logWork (level B k) p J w - log 2 * (∑ t ∈ range k, shortWork (level B t) p p J w)| ≤
      2 * cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  rw [count_work,logWork,charge,charge,mul_sum,← sum_sub_distrib,← duration_cost hw p,mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun q hq => ?_)
  rw [← mul_assoc,← sub_mul]
  exact log_count_error hb (duration_chord p (mem_filter.mp hq).2.1.le) (hd q hq) (he q hq)

theorem octave_bound (hu : ∀ i, ∑ j, u j i = 1) (hw : ∀ j, net J (u j) = 0)
    (ht : ∀ k < n, ∃ l ≥ (0:ℝ), flow Fin.val J 1 k = l • (p (k+1)-p k))
    (hb : 0 < B)
    (hd : ∀ j, ∀ q ∈ gaps (sites Fin.val (u j)), 0 < duration p q → B ≤ duration p q)
    (he : ∀ j, ∀ q ∈ gaps (sites Fin.val (u j)), ‖chord p q‖ ≤ level B k)
    (V : ℕ → ℕ → E)
    (h : ∀ t < k, ∀ i ≤ n, ‖V t i-p i‖ ≤ level B t)
    (hf : ∀ t < k, ∀ i < n, ‖V t (i+1)-V t i‖ ≤ ‖p (i+1)-p i‖) :
    log 2 * (∑ t ∈ range k, ∑ j, shortWork (level B t) p (V t) J (u j)) ≤
      (∑ j, logWork (level B k) p J (u j)) +
        6 * ∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) := by
  have hs := smooth_sum hu hw ht (level_nonneg hb.le) (fun i => (level_succ B i).ge) V k h hf
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hq := (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)).trans
    (by norm_num : (2:ℝ)-1 ≤ 1)
  have hc := sum_le_sum (s := univ) fun j _ =>
    (abs_le.mp (octave_error (hw j) hb (hd j) (he j))).1
  rw [sum_sub_distrib,← mul_sum,sum_neg_distrib,←mul_sum] at hc
  have hz : 0 ≤ ∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  linarith only [hc,mul_le_mul_of_nonneg_left hs hp.le,mul_le_mul_of_nonneg_right hq hz]

end UniqueCFT.Rigidity.Velocity.Circuit
end
