module

public import StressTensor.IsingIII.Collision.Even.Power
public import StressTensor.IsingIII.Collision.Even.Linear
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Moving either point on the magnetic two-point function contributes
the same null jet up to the parity of its order. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.EvenOrder

open Filter QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped ContDiff Topology

variable {K : CorrelationKernel} {x y : Point 2} {s c : ℝ}

theorem D_m_eq_jet (m : ℕ) (K : CorrelationKernel) {k : ℕ} (p : Config 2 k)
    (j : Fin k) (z : Fin 3 → ℂ) :
    D_m m K p j z = jet m (K k) (fun i => Pi.single j (Pi.single i 1)) z p := rfl

/-- The relative coordinate on the two-point configuration space. -/
def difference : Config 2 2 →L[ℝ] Point 2 :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Point 2) 0 -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Point 2) 1

theorem difference_apply (p : Config 2 2) : difference p = p 0 - p 1 := rfl

theorem two_point_germ (hxy : x ≠ y)
    (h : ∀ a b : Point 2, a ≠ b → K 2 ![a, b] = c * radius (a - b) ^ s) :
    K 2 =ᶠ[𝓝 ![x, y]] fun p => c * radius (difference p) ^ s := by
  have hx : difference ![x, y] ≠ 0 := sub_ne_zero.mpr hxy
  filter_upwards [difference.continuous.continuousAt.eventually_ne hx] with p hp
  have he : ![p 0, p 1] = p := by
    funext i
    fin_cases i <;> rfl
  simpa only [he, difference_apply] using h (p 0) (p 1) (sub_ne_zero.mp hp)

/-- A power at separated points can be differentiated to arbitrary
order irrespective of how the kernel is defined on the diagonal. -/
theorem pair_sum (hxy : x ≠ y)
    (h : ∀ a b : Point 2, a ≠ b → K 2 ![a, b] = c * radius (a - b) ^ s)
    (m : ℕ) (z : Fin 3 → ℂ) :
    (∑ j, D_m m K ![x, y] j z) =
      (1 + (-1 : ℂ) ^ m) * c *
        jet m (fun u => radius u ^ s) (fun i => Pi.single i 1) z (x - y) := by
  have hd : ContDiffAt ℝ m (fun u => radius u ^ s) (difference ![x, y]) :=
    (radial_smooth (sub_ne_zero.mpr hxy) s).of_le (by simp)
  have he := two_point_germ hxy h
  have h₀ := jet_pullback m difference (b := fun i => Pi.single 0 (Pi.single i 1))
    (v := fun i => Pi.single i 1) (r := 1) z hd he (by
      intro i
      simp [difference_apply])
  have h₁ := jet_pullback m difference (b := fun i => Pi.single 1 (Pi.single i 1))
    (v := fun i => Pi.single i 1) (r := -1) z hd he (by
      intro i
      simp [difference_apply])
  rw [Fin.sum_univ_two, D_m_eq_jet, D_m_eq_jet, h₀, h₁]
  simp only [difference_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
    Complex.ofReal_neg]
  ring

/-- For odd orders the vacuum pair is annihilated in every direction. -/
theorem odd_pair {m : ℕ} (hm : Odd m) (hxy : x ≠ y)
    (h : ∀ a b : Point 2, a ≠ b → K 2 ![a, b] = c * radius (a - b) ^ s)
    (z : Fin 3 → ℂ) :
    (∑ j, D_m m K ![x, y] j z) = 0 := by
  rw [pair_sum hxy h, hm.neg_one_pow, add_neg_cancel, zero_mul, zero_mul]

end StressTensor.IsingIII.Collision.EvenOrder
end
