module

public import UniqueCFT.Conformal.Domain.Conjugate

/-! Joint graph approximation for bounded local observables in the
standard real subspace of a concrete von Neumann algebra. The frequency
cutoffs and their two real-edge estimates come from its Tomita graph. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain

open Filter Set UniqueCFT.Modular Geometry.Wedge
open scoped Topology ContDiff Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {U : OneParameterUnitaryGroup E} {W : Frame U} {S : Heat U}
    {h : ℝ} {G : Tube S h} {Ω : E} {N : VonNeumannAlgebra E} {A : E →L[ℂ] E}
    {f : ℝ → ℝ} {d R : ℝ}

variable (hΩ : Cyclic N Ω) (hΩ' : Cyclic N.commutant Ω)
    (ha : ∀ t, conjugate (Modular.unitary (standard hΩ hΩ') t) N = N)

/-- A pair of translated real localizations near the origin gives a
uniform modular norm estimate, using the two vacuum norms of A only. -/
theorem modular_window
    (hl : G.LocalBoxes (vacuumPairs N Ω) (vacuumPairs N.commutant Ω)
      (A Ω) (star A Ω) f d R)
    (hd : 0 < d) (hR : 0 < R) (hh : 0 < h)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    (localAction hΩ hΩ' ha).DifferentiableVector (window U f h (A Ω)) ∧
    ‖(localAction hΩ hΩ' ha).J (window U f h (A Ω))‖ ≤
      modularCost (π * (intervalRate d R)^3) f * max ‖A Ω‖ ‖star A Ω‖ :=
  hl.modular_window (localSplit hΩ hΩ' ha) (local_edge hΩ hΩ')
    (commutant_edge hΩ hΩ') hd hR hh hf hc

/-- All real translates on a compact set have the same modular tail
bound whenever the localizing intervals are uniform there. -/
theorem algebra_tail
    (hl : W.Localized G (vacuumPairs N Ω) (vacuumPairs N.commutant Ω)
      (A Ω) (star A Ω) f)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : 0 < h) :
    W.LocalTail (localResolution hΩ hΩ' ha) (window U f h (A Ω)) :=
  hl.tail (localSplit hΩ hΩ' ha) (local_edge hΩ hΩ') (commutant_edge hΩ hΩ') hf hc hh

/-- Joint graph density for bounded observables. A translated time
average must be spacelike only on one open real translation box. -/
theorem bounded_graph
    (hl : W.Localized G (vacuumPairs N Ω) (vacuumPairs N.commutant Ω)
      (A Ω) (star A Ω) f)
    (hs : SpacelikeBox W N Ω A f h)
    (hv : ∀ t, U.U t Ω = Ω) (hw : ∀ v, W.move 0 0 0 v = v)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : 0 < h) :
    (localAction hΩ hΩ' ha).GraphApprox (energy U) U.generatorDomain
      (window U f h (A Ω)) :=
  hl.graphApprox_zero (localSplit hΩ hΩ' ha) (localComplexAction hΩ hΩ' ha)
    (local_edge hΩ hΩ') (commutant_edge hΩ hΩ') hf hc hh
    (hs.localOrbit hv hf.continuous hc rfl) hw

end UniqueCFT.Diamond.Domain
end
