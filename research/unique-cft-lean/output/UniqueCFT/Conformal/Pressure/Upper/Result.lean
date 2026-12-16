module

public import UniqueCFT.Conformal.Pressure.Orbit.Result
public import UniqueCFT.Conformal.Pressure.Upper.Balance
public import UniqueCFT.Entropy.Pressure.Inclusion
import Mathlib.Tactic.Linarith

/-! The relative entropy sum rule for a positive half-sided
translation. Finiteness is needed only on the two inner algebras.
The derivative argument uses the imaginary-axis definition of energy
and does not require the vector to lie in the generator domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.HST

open UniqueCFT.Modular Geometry.Wedge Diamond.Domain
open scoped ENNReal Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H} {U : Flow (Motion H)} {A : TubeAxis H}

/-- The two smaller algebras have finite readings. The crossing
argument also supplies finiteness on the two larger algebras. -/
theorem sum_rule_of_outer (h : HST M Ω U A) (hψ : ‖ψ‖ = 1) (hE : cost A ψ ≠ ⊤)
    (hi : FiniteD M.commutant Ω ψ) {s : ℝ} (hs : 0 < s)
    (hj : FiniteD (conjugate (U s) M) Ω ψ) :
    FiniteD M Ω ψ ∧ FiniteD (conjugate (U s) M).commutant Ω ψ ∧
      D M Ω ψ - D (conjugate (U s) M) Ω ψ +
        (D (conjugate (U s) M).commutant Ω ψ - D M.commutant Ω ψ) =
        2 * π * s * (cost A ψ).toReal := by
  have k := cyclic_conjugate h.cyclic (h.fix s) rfl
  have k' := cyclic_conjugate h.dual (h.fix s) (conjugate_commutant (U s) M).symm
  obtain ⟨m,m',hm⟩ := exists_orbits h.cyclic h.dual h.unit hψ
  obtain ⟨n,n',hn⟩ := exists_orbits k k' h.unit hψ
  exact (h.crosses rfl k k' hm hn).balance h.positive hs hψ hE hi hj

/-- The initial readings on the algebra and commutant are finite. -/
theorem sum_rule (h : HST M Ω U A) (hψ : ‖ψ‖ = 1) (hE : cost A ψ ≠ ⊤)
    (h₁ : FiniteD M Ω ψ) (h₂ : FiniteD M.commutant Ω ψ) {s : ℝ} (hs : 0 < s) :
    FiniteD (conjugate (U s) M) Ω ψ ∧ FiniteD (conjugate (U s) M).commutant Ω ψ ∧
      D M Ω ψ - D (conjugate (U s) M) Ω ψ +
        (D (conjugate (U s) M).commutant Ω ψ - D M.commutant Ω ψ) =
        2 * π * s * (cost A ψ).toReal := by
  have hj := FiniteD.mono h₁ h.unit hψ (h.half s hs.le)
  exact ⟨hj,(h.sum_rule_of_outer hψ hE h₂ hs hj).2⟩

/-- The information drop is bounded by the energy of the given
representative. This version assumes finiteness only on the inner
two algebras. -/
theorem drop_regular (h : HST M Ω U A) {s : ℝ} (hs : 0 < s) (hx : ‖ψ‖ = 1)
    (hp : cost A ψ ≠ ⊤) (hi : FiniteD M.commutant Ω ψ)
    (hj : FiniteD (conjugate (U s) M) Ω ψ) :
    ENNReal.ofReal ((reading M Ω ψ U 0 - reading M Ω ψ U s) / s) ≤
      ENNReal.ofReal (2 * π) * cost A ψ := by
  obtain ⟨_,hf,he⟩ := h.sum_rule_of_outer hx hp hi hs hj
  have hu := FiniteD.le hf hi (PulseWord.Algebra.anti (h.half s hs.le))
  have hh : (D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s ≤
      2 * π * (cost A ψ).toReal := by
    rw [div_le_iff₀ hs]
    linarith only [he,hu]
  rw [reading, Flow.zero, conjugate_one, reading]
  exact (ENNReal.ofReal_le_ofReal hh).trans_eq (by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hp])

end UniqueCFT.Entropy.Pressure.HST
end
