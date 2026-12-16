module

public import UniqueCFT.Conformal.Pressure.Approximation.Sequence
public import UniqueCFT.Conformal.Pressure.Approximation.Common

/-! A form core with finite relative entropies on the outer two algebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Approximation Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

theorem HST.outer_approximation (h : HST M Ω U A) (hx : ‖ξ‖ = 1)
    (_hp : cost A ξ ≠ ⊤) (hs : 0 < s) :
    ∃ v : ℕ → H, Tendsto v atTop (𝓝 ξ) ∧
      Tendsto (fun n => cost A (v n)) atTop (𝓝 (cost A ξ)) ∧
      ∀ n, ‖v n‖ = 1 ∧ cost A (v n) ≠ ⊤ ∧ FiniteD M.commutant Ω (v n) ∧
        FiniteD (conjugate (U s) M) Ω (v n) := by
  obtain ⟨v,hv,hc,hw⟩ := sequence_of_closure h hx hs (unrestricted_closure h ξ)
  refine ⟨v,hv,hc,fun n => ?_⟩
  obtain ⟨hn,hp,hi,hj,_⟩ := hw n
  exact ⟨hn,hp,hi,hj⟩

end UniqueCFT.Entropy.Pressure
end
