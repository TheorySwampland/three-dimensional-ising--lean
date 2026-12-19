module

public import StressTensor.IsingIII.EvenCurrent.Coefficient
import StressTensor.Unitarity.Finite.RealAngle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Tactic.Ring

/-! On a two-dimensional rotation plane, the two real readings form one
complex character. Extracting its positive frequency recovers the initial
reading without any parity assumption. -/

@[expose] public section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial StressTensor.Unitarity StressTensor.Separation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd
open scoped RealInnerProductSpace

variable {m : ℕ}

private theorem extract_of_velocity {f : ℝ → ℂ}
    (h : ∀ t, HasDerivAt f ((m : ℂ) * Complex.I * f t) t) :
    extract (m : ℤ) f = f 0 := by
  let c := (m : ℂ) * Complex.I
  let g := fun t : ℝ => Complex.exp (-c * t) * f t
  have hd (t : ℝ) : HasDerivAt g 0 t := by
    have hi : HasDerivAt (fun s : ℝ => (s : ℂ)) 1 t := by
      simpa using (hasDerivAt_id' t).ofReal_comp
    have hh := (hi.const_mul (-c)).cexp.fun_mul (h t)
    convert hh using 1
    unfold c
    ring
  have he : f = fun t => wave m t * f 0 := by
    funext t
    have hh := is_const_of_deriv_eq_zero (fun a => (hd a).differentiableAt)
      (fun a => (hd a).deriv) t 0
    simp only [g, neg_mul, Complex.exp_neg, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, inv_one, one_mul] at hh
    rw [wave, Int.cast_natCast, mul_right_comm (m : ℂ) (t : ℂ) Complex.I]
    exact (inv_mul_eq_iff_eq_mul₀ (Complex.exp_ne_zero _)).mp hh
  calc
    _ = extract (m : ℤ) (fun t => wave m t * f 0) := congrArg _ he
    _ = _ := by rw [extract_mul_const, extract_wave, ite_eq_left rfl, one_mul]

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
  (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Combine the readings of a state and its angular derivative into a
single character of the positive physical frequency. -/
theorem highest_plane {u w : Space μ}
    (hu : HasDerivAt (fun t => turn hμ 0 1 (t/2) u) w 0)
    (hw : HasDerivAt (fun t => turn hμ 0 1 (t/2) w) (-((m : ℝ)^2) • u) 0)
    (F : Space μ →L[ℝ] ℝ) :
    (m : ℂ) * highest hμ m F u - Complex.I * highest hμ m F w =
      (m : ℂ) * F u - Complex.I * F w := by
  let U (t : ℝ) := turn hμ 0 1 (t/2)
  have ha (s t : ℝ) (x : Space μ) : U (s+t) x = U s (U t x) := by
    unfold U
    rw [add_div, turn_add hμ (by decide : (0 : Fin 3) ≠ 1)]
  let f (x : Space μ) (t : ℝ) : ℂ := (F (U t x) : ℂ)
  have hv {x y : Space μ} (h : HasDerivAt (fun t => U t x) y 0) (t : ℝ) :
      HasDerivAt (f x) (f y t) t :=
    (F.hasFDerivAt.comp_hasDerivAt t (velocity_of_add U ha h t)).ofReal_comp
  let v := fun t => (m : ℂ) * f u t - Complex.I * f w t
  have hd (t : ℝ) : HasDerivAt v ((m : ℂ) * Complex.I * v t) t := by
    have hh := ((hv hu t).const_mul (m : ℂ)).fun_sub ((hv hw t).const_mul Complex.I)
    convert hh using 1
    simp only [v, f, map_smul, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_natCast]
    ring_nf
    simp [Complex.I_sq]
  have he := extract_of_velocity hd
  change extract m ((fun t => (m : ℂ) * f u t) - (fun t => Complex.I * f w t)) = v 0 at he
  rw [map_sub, extract_const_mul, extract_const_mul] at he
  change (m : ℂ) * extract m (f u) - Complex.I * extract m (f w) = _
  rw [he]
  simp only [v, f, U, zero_div, turn_zero]

end StressTensor.IsingIII.EvenCurrent
