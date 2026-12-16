module

public import UniqueCFT.Conformal.Pressure.Upper.Comparison
public import UniqueCFT.Conformal.Pressure.Split.Result

/-! Forward and complementary bounds for a translated cut. Only the
lower estimate uses a finite-energy representative of the joint
vector state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure.HST

open Geometry.Wedge Diamond.Domain
open scoped ENNReal Real

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ ξ : H} {s : ℝ} {A : TubeAxis H} {U : Flow (Motion H)}
    (h : HST M Ω U A) (ha : InnerApproximation M Ω U A s)

include h ha

theorem drop_of_approximation (hi : FiniteD M Ω ψ) (hs : 0 < s) (hx : ξ ∈ copies M ψ) :
    ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) ≤
      ENNReal.ofReal (2 * π) * cost A ξ := by
  have hb := (h.bounds_of_approximation hx.1 hs ha).1 (finiteD_of_copies hx hi)
  rwa [D_of_copies hx, D_of_copies (copies_anti _ (h.half s hs.le) hx)] at hb

theorem drop_le_minimum_of_approximation (hi : FiniteD M Ω ψ) (hs : 0 < s) :
    ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) ≤ minimum M ψ A :=
  le_iInf fun _ => le_iInf fun hx => h.drop_of_approximation ha hi hs hx

theorem minimum_le_drop_of_approximation (hψ : ‖ψ‖ = 1) (hp : cost A ψ ≠ ⊤)
    (hi : FiniteD M.commutant Ω ψ) (hs : 0 < s)
    (hj : FiniteD (conjugate (U s) M) Ω ψ) :
    minimum (conjugate (U s) M) ψ A ≤
      ENNReal.ofReal ((D M Ω ψ - D (conjugate (U s) M) Ω ψ) / s) :=
  h.lower_of_split hψ hp hi hs hj ha ((h.cut s).minima_le hψ hp)

theorem dual_drop_of_approximation (hi : FiniteD (conjugate (U s) M).commutant Ω ψ)
    (hs : 0 < s) :
    ENNReal.ofReal ((D (conjugate (U s) M).commutant Ω ψ - D M.commutant Ω ψ) / s) ≤
      minimum (conjugate (U s) M).commutant ψ A := by
  refine le_iInf fun ξ => le_iInf fun hx => ?_
  have hb := (h.bounds_of_approximation hx.1 hs ha).2 (finiteD_of_copies hx hi)
  rwa [D_of_copies hx, D_of_copies (copies_anti _ (PulseWord.Algebra.anti (h.half s hs.le)) hx)] at hb

end UniqueCFT.Entropy.Pressure.HST
end
