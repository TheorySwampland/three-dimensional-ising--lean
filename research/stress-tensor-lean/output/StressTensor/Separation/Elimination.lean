module

public import Mathlib.RingTheory.Binomial
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Separation of the identity term at fixed radial order. After the
order is fixed there are only finitely many angular frequencies. The
operator (m+1)u(m+1)+m u(m) acts diagonally on their binomial sequences,
so no large-order estimates on coefficients or remainders are required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Filter

/-- Taylor coefficients in the holomorphic displacement. -/
def coeff (a : ℝ) (m : ℕ) : ℂ := Ring.choose (a : ℂ) m

@[simp] theorem coeff_zero (a : ℝ) : coeff a 0 = 1 := Ring.choose_zero_right _

theorem coeff_succ (a : ℝ) (m : ℕ) :
    ((m : ℂ) + 1) * coeff a (m + 1) = ((a : ℂ) - m) * coeff a m := by
  have h := Ring.choose_smul_choose (a : ℂ) (Nat.le_succ m)
  rw [Nat.choose_succ_self_right, Nat.succ_eq_add_one, Nat.add_sub_cancel_left, Ring.choose_one_right, nsmul_eq_mul,
    Nat.cast_succ, mul_comm (Ring.choose (a : ℂ) m)] at h
  exact h

theorem coeff_ne {a : ℝ} (ha : a < 0) (m : ℕ) : coeff a m ≠ 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : (a : ℂ) - m ≠ 0 := sub_ne_zero.mpr (by
      intro h
      have he := congrArg Complex.re h
      simp only [Complex.ofReal_re, Complex.natCast_re] at he
      exact ha.not_ge (he.symm ▸ Nat.cast_nonneg m))
    intro h
    have hh := coeff_succ a m
    rw [h, mul_zero] at hh
    exact mul_ne_zero hn ih hh.symm

/-- For fixed n, frequencies from the nonconstant channels are separated
from the vacuum. Repeated frequencies among those channels are harmless. -/
theorem eliminate {ι : Type*} (s : Finset ι) (a : ℝ) (ha : a < 0)
    (b : ι → ℝ) (hb : ∀ i ∈ s, b i ≠ a) (c : ι → ℂ) (z : ℂ)
    (he : ∀ᶠ m in atTop, z * coeff a m + ∑ i ∈ s, c i * coeff (b i) m = 0) :
    z = 0 := by
  classical
  induction s using Finset.induction_on generalizing z c with
  | empty =>
    obtain ⟨m, hm⟩ := he.exists
    simp only [Finset.sum_empty, add_zero] at hm
    exact (mul_eq_zero.mp hm).resolve_right (coeff_ne ha _)
  | @insert j s hj ih =>
    have hja : (a : ℂ) - (b j : ℂ) ≠ 0 :=
      sub_ne_zero.mpr (Complex.ofReal_injective.ne (hb j (Finset.mem_insert_self _ _)).symm)
    apply (mul_eq_zero.mp (ih (fun i hi => hb i (Finset.mem_insert_of_mem hi))
      (fun i => c i * ((b i : ℂ) - (b j : ℂ))) (z * ((a : ℂ) - (b j : ℂ))) ?_)).resolve_right hja
    filter_upwards [he, (tendsto_add_atTop_nat 1).eventually he] with m h₀ h₁
    have hterm (d : ℝ) (w : ℂ) :
        ((m : ℂ) + 1) * (w * coeff d (m + 1)) +
          ((m : ℂ) - (b j : ℂ)) * (w * coeff d m) =
          w * ((d : ℂ) - (b j : ℂ)) * coeff d m := by
      rw [mul_left_comm _ w _, coeff_succ]
      ring
    have h := congrArg₂ (· + ·)
      (congrArg (((m : ℂ) + 1) * ·) h₁)
      (congrArg (((m : ℂ) - (b j : ℂ)) * ·) h₀)
    simp only [Finset.sum_insert hj, mul_add, Finset.mul_sum, mul_zero, add_zero] at h
    rw [add_add_add_comm, hterm, add_add_add_comm, hterm, sub_self, mul_zero, zero_mul, zero_add,
      ← Finset.sum_add_distrib] at h
    simpa only [hterm] using h

/-- In a plane, a mode of degree q and angular index k contributes the
Euler exponent (q+k)/2−Δ. Strict inequality in just one direction suffices. -/
theorem vacuum_coefficient {ι : Type*} (s : Finset ι) {Δ : ℝ} (hd : 0 < Δ)
    (q : ι → ℝ) (k : ι → ℤ) (ht : ∀ i ∈ s, |(k i : ℝ)| < q i)
    (c : ι → ℂ) (z : ℂ)
    (he : ∀ᶠ m in atTop, z * coeff (-Δ) m +
      ∑ i ∈ s, c i * coeff ((q i + (k i : ℝ)) / 2 - Δ) m = 0) :
    z = 0 := by
  refine eliminate s (-Δ) (neg_lt_zero.mpr hd) _ ?_ c z he
  intro i hi
  have h := (abs_lt.mp (ht i hi)).1
  exact ne_of_gt (by linarith)

end StressTensor.Separation
end
