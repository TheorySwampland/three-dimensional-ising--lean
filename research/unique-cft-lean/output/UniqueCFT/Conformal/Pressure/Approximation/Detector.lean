module

public import UniqueCFT.Conformal.Pressure.Approximation.Sequence
public import UniqueCFT.Conformal.Pressure.Approximation.Common

/-! A bounded detector state admits approximations with simultaneous
relative entropy convergence on all translated subalgebras. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Approximation Diamond.Domain Geometry.Wedge Filter Set MeasureTheory
open scoped InnerProductSpace ENNReal Topology Interval

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : TubeAxis H} {U : Flow (Motion H)} {M N : VonNeumannAlgebra H}
    {Ω ξ : H} {K s r : ℝ}

theorem HST.detector_approximation (h : HST M Ω U A) (hx : ‖ξ‖ = 1)
    {Z : H →L[ℂ] H} (hz : Z ∈ M.commutant) (he : Z Ω = ξ) (hs : 0 < s) :
    ∃ v : ℕ → H, Tendsto v atTop (𝓝 ξ) ∧
      (∀ n, ‖v n‖ = 1 ∧ cost A (v n) ≠ ⊤ ∧ FiniteD M.commutant Ω (v n) ∧
        FiniteD (conjugate (U s) M) Ω (v n)) ∧
      ∀ N ≤ conjugate (U s) M,
        Tendsto (fun n => D N Ω (v n)) atTop (𝓝 (D N Ω ξ)) := by
  have hd : ξ ∈ closure (testSet M Ω (fun K => K = 4*‖Z‖+1)) :=
    he ▸ common_closure h hz rfl
  obtain ⟨v,hv,_,hw⟩ := sequence_of_closure h hx hs hd
  refine ⟨v,hv,fun n => ?_,fun N hn => ?_⟩
  · obtain ⟨hu,hp,hi,hj,_⟩ := hw n
    exact ⟨hu,hp,hi,hj⟩
  · apply dominated_tendsto (K := 2*(4*‖Z‖+1)) h.unit (fun n => (hw n).1) _ hv
    intro n
    obtain ⟨_,_,_,_,K,rfl,hK⟩ := hw n
    exact hK.mono hn

end UniqueCFT.Entropy.Pressure
end
