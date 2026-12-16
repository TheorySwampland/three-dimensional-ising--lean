module

public import UniqueCFT.Model.Cut
public import UniqueCFT.Conformal.Pressure.NotchPhysical

/-! Exact tube duality at the balanced magnetic tangent. Only
countably many radii are lost over a countable family of monotone
mesh choices, simultaneously for all finite straight-ended words. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.BalancedTangent

open Filter MeasureTheory Set Metric Entropy Entropy.Pulse Entropy.Planar Entropy.PulseWord
open Geometry.Wedge Geometry.Pulse GNS.Spectrum
open QFTInfra.WightmanAxiom QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x r δ τ k : ℝ} {R : WightmanFamily 2}
    (h : BalancedTangent ν p α t μ y x) (hR : IsWightmanReconstruction μ R)
    (hα : 0 < α) (ha : α < 1/2)

include hα ha

theorem tube_duality (d : RailSchedule (completedGround h.field hR).net (GNS.vacuum R) r)
    (s : Speed r δ τ k) (V : RailMotion (completedGround h.field hR).net (GNS.vacuum R) r)
    (hf : ∀ w : PulseWord.Path, GoodTube (planeNet (completedGround h.field hR).net) r
      (duration δ w)) : TubeDuality (completedGround h.field hR).net s := by
  let D := canonical (ν := ν) h.field
  intro w hw
  exact D.tube_duality (ν := ν) h.field (Wick.orientedPlane h.field hR)
    (Wick.orientedPlane_vacuum h.field hR) (GNS.represented_disk h.field hR D)
    (h.cuts hR hα ha) (h.isolated_cost hR hα ha) d (GNS.vacuum_information R)
    (PulseWord.Algebra.spatialRepresents (GNS.vacuum_information R).unit) s V hf hw

theorem tube_duality_ae {ι : Type*} [Countable ι]
    (f : ι → ℝ → ℝ) (hf : ∀ i, MonotoneOn (f i) (Ioi 0)) :
    let N := (completedGround h.field hR).net
    ∀ᵐ r : ℝ, ∀ (i : ι) (τ k : ℝ), ∀ s : Speed r (f i r) τ k,
      RailSchedule N (GNS.vacuum R) r → RailMotion N (GNS.vacuum R) r → TubeDuality N s := by
  let D := canonical (ν := ν) h.field
  let M := planeNet (completedGround h.field hR).net
  have ho : Notch.Outer M := by
    unfold M
    rw [D.represent_planeNet_eq (ν := ν) h.field (Wick.orientedPlane h.field hR)
      (GNS.represented_disk h.field hR D)]
    exact D.notch_outer (ν := ν) h.field (Wick.orientedPlane h.field hR)
  have hh (i : ι) := countable_bad_mesh ho (GNS.completed_local h.field hR).isotone (f i) (hf i)
  have he : ∀ᵐ r : ℝ, ∀ i, ¬ (0 < r ∧ 0 ≤ f i r ∧ ∃ w : PulseWord.Path,
      ¬ GoodTube M r (duration (f i r) w)) := by
    apply ae_all_iff.mpr
    intro i
    simpa only [ae_iff,not_not,mem_ofPred_eq] using (hh i).measure_zero (volume : Measure ℝ)
  filter_upwards [he] with r hr
  intro i τ k s d V
  exact h.tube_duality hR hα ha d s V (fun w => of_not_not fun hn =>
    hr i ⟨s.radius,s.step.le,w,hn⟩)

end UniqueCFT.BalancedTangent
end
