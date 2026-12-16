module

public import UniqueCFT.Analysis.Rigidity.Velocity.CircuitSmooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The total price of the long gaps over a discrete family of
scales is bounded by four times the original transport cost.
This estimate is independent of the number of scales. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Circuit

open Finset
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]
    {n : ℕ} {p : ℕ → E} {J : Fin (n+1) → E} {s : ℕ → ℝ}
    {w : Fin (n+1) → ℝ} {u : ι → Fin (n+1) → ℝ}

theorem scale_price (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 2*s i ≤ s (i+1))
    (k : ℕ) {d : ℝ} (h : 0 ≤ d) :
    (∑ i ∈ range k, if s i < d then s i else 0) ≤ min (2*d) (s k) := by
  induction k with
  | zero =>
    rw [sum_range_zero]
    exact le_min (by linarith) (hs _)
  | succ k ih =>
    rw [sum_range_succ]
    obtain ⟨h₁,h₂⟩ := le_min_iff.mp ih
    split
    · exact le_min (by linarith) (by linarith only [h₂,hd k])
    rw [add_zero]
    exact le_min h₁ (by linarith only [h₂,hs k,hd k])

theorem longFee_sum (hw : net J w = 0) (p : ℕ → E)
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 2*s i ≤ s (i+1)) (k : ℕ) :
    (∑ i ∈ range k, longFee (s i) p J w) ≤
      4*cost (fun i => ‖p (i+1)-p i‖) n Fin.val J w := by
  simp only [longFee,sum_filter]
  rw [sum_comm,← duration_cost hw p,mul_sum]
  refine sum_le_sum fun q _ => ?_
  have he (i : ℕ) : (if s i < duration p q then 2*s i*‖flow Fin.val J w q.1‖ else 0) =
      2*(if s i < duration p q then s i else 0)*‖flow Fin.val J w q.1‖ := by
    split <;> simp
  simp only [he,← sum_mul,← mul_sum]
  have ht := (scale_price hs hd k (duration_nonneg p q)).trans (min_le_left _ _)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith only [ht]) (norm_nonneg _)

theorem smooth_sum (hu : ∀ i, ∑ j, u j i = 1) (hw : ∀ j, net J (u j) = 0)
    (ht : ∀ k < n, ∃ l ≥ (0:ℝ), flow Fin.val J 1 k = l • (p (k+1)-p k))
    (hs : ∀ i, 0 ≤ s i) (hd : ∀ i, 2*s i ≤ s (i+1))
    (V : ℕ → ℕ → E) (k : ℕ)
    (h : ∀ t < k, ∀ i ≤ n, ‖V t i-p i‖ ≤ s t)
    (he : ∀ t < k, ∀ i < n, ‖V t (i+1)-V t i‖ ≤ ‖p (i+1)-p i‖) :
    (∑ t ∈ range k, ∑ j, shortWork (s t) p (V t) J (u j)) ≤
      (∑ j, ∑ t ∈ range k, shortWork (s t) p p J (u j)) +
        4*∑ j, cost (fun i => ‖p (i+1)-p i‖) n Fin.val J (u j) := by
  have hh := sum_le_sum (s := range k) fun t ht' =>
    smooth_short hu hw (h t (mem_range.mp ht')) (he t (mem_range.mp ht')) ht
  rw [sum_add_distrib,sum_comm (s := range k) (t := univ)
    (f := fun t j => shortWork (s t) p p J (u j)),
    sum_comm (s := range k) (t := univ) (f := fun t j => longFee (s t) p J (u j))] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  rw [mul_sum]
  exact sum_le_sum fun j _ => longFee_sum (hw j) p hs hd k

end UniqueCFT.Rigidity.Velocity.Circuit
end
