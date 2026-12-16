module

public import NonGaussianQFT.Sliding.Geometry
public import NonGaussianQFT.Mirror.MMS

/-!
# Directional two-step differences on the lattice

The reflection-positivity estimates supplied by the sliding argument
use increments of two. That increment suffices for the mirror problem,
because the sum and difference of the terminal heights have equal parity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Mirror

open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Sliding

/-- Integrate a lower bound on the second difference of an even function.
On the odd sublattice, the first step starts at -1 and ends at 1. -/
theorem even_step_drop {f : ℤ → ℝ} {A K : ℝ} (he : ∀ t : ℤ, f (-t) = f t)
    {n : ℕ} (h₂ : ∀ t : ℕ, t ≤ n →
      K * ((f t - f ((t : ℤ) + 2)) - (f ((t : ℤ) - 2) - f t)) ≤ 2 * A) :
    K * (f n - f ((n : ℤ) + 2)) ≤ ((n : ℝ) + 1) * A := by
  induction n using Nat.twoStepInduction with
  | zero =>
    have h := h₂ 0 le_rfl
    norm_num only [Nat.cast_zero, zero_add, zero_sub, he] at h ⊢
    linarith only [h]
  | one =>
    have h := h₂ 1 le_rfl
    norm_num only [Nat.cast_one] at h ⊢
    rw [he 1] at h
    linarith only [h]
  | more n ih _ =>
    have h := h₂ (n + 2) le_rfl
    have hi := ih (fun t ht => h₂ t (by omega))
    push_cast at h ⊢
    rw [add_sub_cancel_right] at h
    linarith only [h, hi]

/-- Restrict the two-point function to one lattice coordinate line. -/
def correlationLine (ν : CriticalState) (i : Fin 3) (z : Site) (t : ℤ) : ℝ :=
  spinCorrelation ν (Function.update z i t)

variable (ν : CriticalState) (i : Fin 3) (z : Site)

theorem correlationLine_even (t : ℤ) :
    correlationLine ν i z (-t) = correlationLine ν i z t := by
  simpa only [correlationLine, Function.update_self, Function.update_idem] using
    ν.spinCorrelation_reflect (Function.update z i t) i

theorem correlationLine_second (t : ℤ) :
    second (spinCorrelation ν) (hop i) (Function.update z i t) =
      correlationLine ν i z (t - 2) - correlationLine ν i z t -
        (correlationLine ν i z t - correlationLine ν i z (t + 2)) := by
  have hm : Function.update z i t - hop i = Function.update z i (t - 2) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h, hop_ne h]
  have hp : Function.update z i t + hop i = Function.update z i (t + 2) := by
    funext j
    by_cases h : j = i
    · subst j; simp
    · simp [h, hop_ne h]
  rw [second, hm, hp]
  rfl

variable {k n : ℕ}

/-- Far along the normal direction the derivative bound follows by
averaging along a forward ray and controlling its second difference. -/
theorem correlationLine_drop_along (hk : 0 < k) (hn : 8 * k ≤ n) :
    (k : ℝ) * (correlationLine ν i z n - correlationLine ν i z ((n : ℤ) + 2)) ≤
      2 * axialCorrelation ν k := by
  let a (t : ℕ) := correlationLine ν i z ((n : ℤ) + 2 * t)
  have ha (t : ℕ) : 0 ≤ a t := ν.spinCorrelation_nonneg _
  have hb : a 0 ≤ axialCorrelation ν k := by
    refine (ν.spinCorrelation_le_axial (Function.update z i ((n : ℤ) + 2 * (0 : ℕ))) i).trans
      (ν.axial_antitone ?_)
    rw [Function.update_self]
    omega
  have hc (t : ℕ) : (k : ℝ)^2 * dec (dec a) t ≤ axialCorrelation ν k := by
    let u := (n : ℤ) + 2 * ((t + 1 : ℕ) : ℤ)
    have he : dec (dec a) t = second (spinCorrelation ν) (hop i) (Function.update z i u) := by
      rw [correlationLine_second, show u - 2 = (n : ℤ) + 2 * t by dsimp [u]; omega,
        show u + 2 = (n : ℤ) + 2 * ((t + 1 + 1 : ℕ) : ℤ) by dsimp [u]; omega]
      rfl
    rw [he]
    refine (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg (k : ℝ))).trans
      (second_along ν.selectionMMS hk i ?_)
    rw [Function.update_self]
    dsimp [u]
    omega
  simpa only [dec, a, Nat.cast_zero, Nat.cast_one, zero_add, mul_zero, add_zero, mul_one]
    using forward_drop_bound hk ha hb hc

/-- For a large transverse displacement, evenness integrates the second
difference with a linear gain in the distance from the symmetry plane. -/
theorem correlationLine_drop_transverse (hk : 0 < k) {j : Fin 3} (hj : j ≠ i)
    (hn : 16 * k + n ≤ (z j).natAbs) :
    (k : ℝ)^2 * (correlationLine ν i z n - correlationLine ν i z ((n : ℤ) + 2)) ≤
      ((n : ℝ) + 1) * axialCorrelation ν k := by
  apply even_step_drop (correlationLine_even ν i z)
  intro t ht
  have h := second_transverse ν.selectionMMS hk hj (x := Function.update z i t) (by
    rw [Function.update_self, Function.update_of_ne hj, ← Int.natCast_natAbs,
      ← Int.natCast_natAbs]
    omega)
  rw [correlationLine_second] at h
  rw [← neg_sub]
  exact (mul_le_mul_of_nonneg_left (neg_le_abs _) (sq_nonneg _)).trans h

/-- Both estimates combine into one bound valid for a full outward ray. -/
theorem correlationLine_drop (hk : 0 < k) (hd : 24 * k ≤ latticeRadius z)
    (hn : (z i).natAbs ≤ n) :
    (k : ℝ)^2 * (correlationLine ν i z n - correlationLine ν i z ((n : ℤ) + 2)) ≤
      ((n : ℝ) + 1) * axialCorrelation ν k := by
  by_cases ht : 8 * k ≤ n
  · rw [sq, mul_assoc]
    refine (mul_le_mul_of_nonneg_left (correlationLine_drop_along ν i z hk ht)
      (Nat.cast_nonneg k)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show k * 2 ≤ n + 1 by omega))
      (ν.spinCorrelation_nonneg _)
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
      (fun j => (z j).natAbs)
    rw [latticeRadius, hj] at hd
    have hji : j ≠ i := by rintro rfl; omega
    exact correlationLine_drop_transverse ν i z hk hji (by omega)

end UniqueCFT.Mirror

end
