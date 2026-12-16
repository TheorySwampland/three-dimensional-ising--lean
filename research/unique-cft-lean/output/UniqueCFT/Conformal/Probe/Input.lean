module

public import UniqueCFT.Conformal.Probe.LocalReports
public import UniqueCFT.Conformal.Probe.Moment
import Mathlib.Tactic.NormNum

/-! Positive likelihood moments for the actual interior input, including
the case where it is observed on a different grid from the model. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Mixture.LocalExperiment

open MeasureTheory QFTInfra.Foundation Probe Collision
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open Lattice.Collision

universe u
variable {E F Ω : Type*} {B : Type u} [Fintype Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]
    [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    [MeasurableSpace B] [BorelSpace B] [FiniteDimensional ℝ B]
    {I : Finset Site} {ν : CriticalState} {C P L w T H W q : ℝ}
    {b : ↥I → B} (e : LocalExperiment E B F Ω (↥I → Bool))
    {D U : Set (Point 2)} {f g : Point 2 → Point 2} {v : Point 2 → ℝ}
    {A G : Point 2 → Point 2 →L[ℝ] Point 2}
    [IsFiniteMeasure (volume.restrict U)] [IsFiniteMeasure (volume.restrict (f '' U))]

/-- The input chart can differ from both endpoint charts. Only its
own exterior directions and the Gram identity of its interior are used. -/
theorem input_of_local_reports
    (p : Parameter.{u} ν P C L)
    (hloc : Overlap.LocalWindows.{u} ν p.γ C p.W p.c p.K p.δ)
    (hw : 0 < w) (hδ : w ≤ p.δ)
    (h : LocalReports ν C L w (f '' U) T T b b) (hT : 1 ≤ w * T)
    (hp : Patch D U f g A G H)
    (hρ : e.outsideLaw = Overlap.inputLaw b)
    (he : posterior e.q (exterior e.L e.U) = Overlap.exteriorPrior b)
    (hs : Pairing (volume.restrict U) (interiorSignal e.L e.U) (interiorSignal e.L e.U)
      (profile (field ν I T) (line f g) v 0) (profile (field ν I T) (line f g) v 0))
    (hm : ∀ σ, Measurable (profile (field ν I T) (line f g) v 0 σ))
    (hv : ∀ᵐ x ∂volume.restrict U, |v x| ≤ W) (hq : 1 ≤ q)
    (hr : amplification q ^ 2 *
      (W ^ 2 * kernelRatio (p.geometry hw hδ).s 8 p.derivativeConstant) ≤ 1 / 2) :
    RpowBound e.reference e.input q 2 := by
  refine e.input_of_window (ν := volume.restrict (f '' U)) hs (measurable_field ν I T)
    (J := 8) (by norm_num) p.dose_pos p.moment p.label_le_derivative ?_ ?_ hv hm hq hr
  · rw [hρ, he]
    exact h.window p hloc hw hδ hT hT
  · intro n
    have hj : (2 : ℝ) ^ Module.finrank ℝ (Point 2) = 8 := by
      change (2 : ℝ) ^ Module.finrank ℝ (Fin 3 → ℝ) = 8
      norm_num
    rw [← hj]
    exact hp.endpoint volume (Set.left_mem_Icc.mpr zero_le_one) n

end UniqueCFT.Observation.Mixture.LocalExperiment
end
