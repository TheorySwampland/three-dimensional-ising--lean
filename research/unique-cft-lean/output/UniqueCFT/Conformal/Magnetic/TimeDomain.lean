module

public import UniqueCFT.Conformal.Magnetic.DiamondCutoff
public import UniqueCFT.Conformal.Domain.Smooth
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Time averaging a sharp-time vector both makes its orbit smooth
and places it in a prescribed closed real vacuum subspace. The latter
uses the same bounded operator approximations as the energy argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open Diamond.Domain Filter MeasureTheory UniqueCFT.Modular
open scoped Topology ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {Ω : E} {U : OneParameterUnitaryGroup E} {L P : VonNeumannAlgebra E}
    {f : ℝ → ℝ} {h : ℝ} {x : E}

theorem smooth_window (U : OneParameterUnitaryGroup E)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (hh : h ≠ 0) (x : E) :
    SmoothVector U (window U f h x) := by
  let g := fun s : ℝ => U.U (-h * s) x
  have hg : Continuous g := (U.continuous x).comp (continuous_const.mul continuous_id)
  have hd := hc.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ) hf
    (hg.locallyIntegrable (μ := volume))
  unfold SmoothVector
  simp_rw [window_orbit U hf.continuous hc hh]
  exact hd.comp (show ContDiff ℝ ∞ (fun t : ℝ => -t / h) by fun_prop)

theorem TimeFits.local_window (ht : TimeFits U h L P)
    (hv : ∀ t, U.U t Ω = Ω)
    (hf : Continuous f) (hc : HasCompactSupport f) (hs : ∀ s ∈ tsupport f, |s| ≤ 1)
    (ha : ∃ A : ℕ → E →L[ℂ] E, (∀ n, A n ∈ L ∧ IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n Ω) atTop (𝓝 x)) :
    window U f h x ∈ localSpace P Ω := by
  obtain ⟨A, hm, hl⟩ := ha
  apply (localSpace P Ω).isClosed.mem_of_tendsto
    (((continuous_window U hf hc h).tendsto x).comp hl)
  refine Eventually.of_forall fun n => ?_
  change window U f h (A n Ω) ∈ localSpace P Ω
  rw [← timeCutoff_vacuum U hf hc hv]
  exact selfAdjoint_mem (ht.mem hf hc hs (hm n).1) (timeCutoff_self U hf hc h (hm n).2) Ω

end UniqueCFT.Magnetic
end
