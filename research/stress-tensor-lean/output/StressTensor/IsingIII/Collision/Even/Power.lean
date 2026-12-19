module

public import StressTensor.IsingIII.Collision.Even.Radial
import UniqueCFT.Analysis.Newton
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Contracting a radial power with a null direction eliminates all
terms arising from differentiation of the linear phase. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {x : Point 2} {z : Fin 3 → ℂ} {s : ℝ}

/-- Differentiating the phase contributes a multiple of the null square. -/
theorem null_step (hx : x ≠ 0) (hz : (∑ i, z i * z i) = 0) (m : ℕ) (s : ℝ) (c : ℂ)
    {f : Point 2 → ℂ} (hf : ∀ y, y ≠ 0 → f y = c * phase z y ^ m * ↑(radius y ^ s)) :
    (∑ i, z i * deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0) =
      c * s * phase z x ^ (m + 1) * ↑(radius x ^ (s - 2)) := by
  have hi (i : Fin 3) :
      z i * deriv (fun t : ℝ => f (x + t • Pi.single i 1)) 0 =
        (c * m * phase z x ^ (m - 1) * ↑(radius x ^ s)) * (z i * z i) +
        (c * s * phase z x ^ m * ↑(radius x ^ (s - 2))) * (z i * ↑(x i)) := by
    have he := (((phase_deriv x z i).fun_pow m).const_mul c).fun_mul
      (radial_deriv hx s i).ofReal_comp
    have hd := he.congr_of_eventuallyEq (f₁ := fun t : ℝ => f (x + t • Pi.single i 1)) (by
      filter_upwards [(axis_deriv x i).continuousAt.eventually_ne
        (show x + (0 : ℝ) • Pi.single i 1 ≠ 0 by simpa using hx)] with t ht
      exact hf _ ht)
    rw [hd.deriv]
    simp only [zero_smul, add_zero, Complex.ofReal_mul]
    ring
  simp only [hi, Finset.sum_add_distrib, ← Finset.mul_sum, hz, mul_zero, zero_add]
  rw [← phase]
  ring

/-- The null derivative of a Euclidean radial power at every nonzero point. -/
theorem jet_power (hx : x ≠ 0) (hz : (∑ i, z i * z i) = 0) (m : ℕ) (s : ℝ) :
    jet m (fun y => radius y ^ s) (fun i => Pi.single i 1) z x =
      ↑(∏ i ∈ Finset.range m, (s - 2 * (i : ℝ))) *
        phase z x ^ m * ↑(radius x ^ (s - 2 * (m : ℝ))) := by
  induction m generalizing x with
  | zero => simp [jet_zero]
  | succ m ih =>
    rw [jet_succ (radial_smooth hx s), null_step hx hz m (s - 2 * (m : ℝ))
      (↑(∏ i ∈ Finset.range m, (s - 2 * (i : ℝ)))) (fun _ hy => ih hy)]
    rw [Finset.prod_range_succ, Complex.ofReal_mul, Nat.cast_succ,
      show s - 2 * ((m : ℝ) + 1) = s - 2 * (m : ℝ) - 2 by ring]

/-- The coefficient cannot vanish for a negative power or a power
strictly between zero and two. -/
theorem coefficient_ne_zero (m : ℕ) (hs : s ≠ 0) (hs' : s < 2) :
    (∏ i ∈ Finset.range m, (s - 2 * (i : ℝ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  by_cases hi : i = 0
  · simpa [hi] using hs
  have hi' : 1 ≤ (i : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi
  linarith

theorem jet_power_ne_zero (hx : x ≠ 0) (hz : (∑ i, z i * z i) = 0)
    (hne : phase z x ≠ 0) (m : ℕ) (hs : s ≠ 0) (hs' : s < 2) :
    jet m (fun y => radius y ^ s) (fun i => Pi.single i 1) z x ≠ 0 := by
  have hr : 0 < radius x := by simpa only [sub_zero] using UniqueCFT.radius_sub_pos hx
  rw [jet_power hx hz]
  exact mul_ne_zero
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (coefficient_ne_zero m hs hs')) (pow_ne_zero _ hne))
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr _).ne')

end StressTensor.IsingIII.Collision.EvenOrder
end
