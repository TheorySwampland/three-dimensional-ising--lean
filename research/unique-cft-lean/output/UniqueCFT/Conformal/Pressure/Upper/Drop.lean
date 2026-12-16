module

public import UniqueCFT.Conformal.Pressure.Upper.Conditional
public import UniqueCFT.Conformal.Pressure.Approximation.Outer

/-! Purification bounds for a positive half-sided translation. The
forward upper bound uses only finiteness on the initial algebra.
Neither an energy bound nor commutant finiteness is imposed on the
original representative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.HST

open Geometry.Wedge Diamond.Domain
open scoped ENNReal Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H} {U : Flow (Motion H)} {A : TubeAxis H}

theorem inner_approximation (h : HST M Ω U A) {s : ℝ} (hs : 0 < s) :
    InnerApproximation M Ω U A s :=
  fun hx hp => h.outer_approximation hx hp hs

theorem drop_le (h : HST M Ω U A) (_hψ : ‖ψ‖ = 1) (hi : FiniteD M Ω ψ)
    {s : ℝ} (hs : 0 < s) {ξ : H} (hx : ξ ∈ copies M ψ) :
    ENNReal.ofReal ((reading M Ω ψ U 0 - reading M Ω ψ U s) / s) ≤
      ENNReal.ofReal (2 * π) * cost A ξ := by
  rw [reading, Flow.zero, conjugate_one]
  exact h.drop_of_approximation (h.inner_approximation hs) hi hs hx

theorem drop_le_minimum (h : HST M Ω U A) (_hψ : ‖ψ‖ = 1) (hi : FiniteD M Ω ψ)
    {s : ℝ} (hs : 0 < s) :
    ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) ≤ minimum M ψ A :=
  h.drop_le_minimum_of_approximation (h.inner_approximation hs) hi hs

theorem dual_drop_le_minimum (h : HST M Ω U A) {s : ℝ} (hs : 0 < s)
    (hi : FiniteD (conjugate (U s) M).commutant Ω ψ) :
    ENNReal.ofReal ((D (conjugate (U s) M).commutant Ω ψ - D M.commutant Ω ψ) / s) ≤
      minimum (conjugate (U s) M).commutant ψ A :=
  h.dual_drop_of_approximation (h.inner_approximation hs) hi hs

theorem minimum_le_drop (h : HST M Ω U A) (hψ : ‖ψ‖ = 1) (hp : cost A ψ ≠ ⊤)
    (hi : FiniteD M.commutant Ω ψ) {s : ℝ} (hs : 0 < s)
    (hj : FiniteD (conjugate (U s) M) Ω ψ) :
    minimum (conjugate (U s) M) ψ A ≤
      ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) :=
  h.minimum_le_drop_of_approximation (h.inner_approximation hs) hψ hp hi hs hj

end UniqueCFT.Entropy.Pressure.HST
end
