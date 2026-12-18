module

public import StressTensor.Separation.Exchange
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Smooth dependence of all coefficients in a fixed finite family of
characters, by removing one character at a time with a translation. -/

@[expose] public section
noncomputable section
namespace StressTensor.Separation

open Unitarity
open scoped ContDiff

theorem wave_translate (k : ℤ) (t h : ℝ) :
    wave k (t+h) = wave k t * wave k h := by
  simp only [wave, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}
    {n : WithTop ℕ∞}

theorem smooth_wave_sum (s : Finset ℤ) (b : E → ℤ → ℂ)
    (hf : ∀ t, ContDiffAt ℝ n (fun y => ∑ k ∈ s, b y k * wave k t) x) :
    ∀ k ∈ s, ContDiffAt ℝ n (fun y => b y k) x := by
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert j s hj ih =>
    have ho (k : ℤ) (hk : k ∈ s) : ContDiffAt ℝ n (fun y => b y k) x := by
      have hne : k ≠ j := ne_of_mem_of_not_mem hk hj
      obtain ⟨t,ht⟩ := Function.ne_iff.mp (wave_injective.ne hne)
      let c := fun y i => b y i * (wave i t - wave j t)
      have he (a : ℝ) (y : E) : (∑ i ∈ s, c y i * wave i a) =
          (∑ i ∈ insert j s, b y i * wave i (t+a)) -
          wave j t * (∑ i ∈ insert j s, b y i * wave i a) := by
        rw [Finset.sum_insert hj, Finset.sum_insert hj, mul_add, add_sub_add_comm,
          wave_translate, show b y j * (wave j t * wave j a) -
          wave j t * (b y j * wave j a) = 0 by ring, zero_add,
          Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [wave_translate]
        dsimp [c]
        ring
      have hh := ih c (fun a => by
        simp_rw [he]
        exact (hf (t+a)).sub (contDiffAt_const.mul (hf a))) k hk
      have hd := hh.mul (contDiffAt_const (c := (wave k t - wave j t)⁻¹))
      simpa only [c, mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr ht), mul_one] using hd
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl|hk
    · have hi := hf 0
      simp only [Finset.sum_insert hj, wave, Complex.ofReal_zero, mul_zero, zero_mul,
        Complex.exp_zero, mul_one] at hi
      have hsum : ContDiffAt ℝ n (fun y => ∑ i ∈ s, b y i) x :=
        ContDiffAt.sum (fun i hi => ho i hi)
      simpa only [add_sub_cancel_right] using hi.sub hsum
    · exact ho k hk

theorem smooth_extract {d : ℝ} {f : E → ℝ → ℂ} (h : ∀ y, Frequencies d (f y))
    (hf : ∀ t, ContDiffAt ℝ n (fun y => f y t) x) (k : ℤ) :
    ContDiffAt ℝ n (fun y => extract k (f y)) x := by
  by_cases hk : k ∈ band d
  · refine smooth_wave_sum (band d) (fun y i => extract i (f y)) ?_ k hk
    intro t
    simp_rw [← (h _).reconstruct]
    exact hf t
  simp_rw [(h _).extract_zero (le_of_not_gt (mt mem_band.mpr hk))]
  exact contDiffAt_const

end StressTensor.Separation
end
