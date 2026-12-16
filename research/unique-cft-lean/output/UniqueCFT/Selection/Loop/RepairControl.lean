module

public import UniqueCFT.Selection.Loop.RepairAperture
public import UniqueCFT.Selection.Loop.RepairSample

/-! For a physical angular probe, testing, finite costs, common bulk and
rotational balance hold automatically. The remaining interior estimate
is a scalar limit of the measured unweighted masses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Filter UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile} (Q : AngularProbe P Ω)
    {S : Finset Site → ℝ} {M : ℝ}

def series (h : StripEntropy S M) (a : RepairAperture P) (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    Sample Ω → RepairSample := Q.repair h t ij (a.tiny ij.1)

theorem series_test (h : StripEntropy S M) (a : RepairAperture P) (t : ℕ → ℝ) :
    ∃ m : ℕ × ℕ → RepairReading, ∀ ij, RepairTest (Q.law t ij)
      (fun z => (Q.series h a t ij z).reduced) (m ij) :=
  Classical.axiomOfChoice (fun ij => (Q.repair_finite h t ij (a.tiny ij.1)).1)

theorem series_control (h : StripEntropy S M) (a : RepairAperture P) (t : ℕ → ℝ)
    {p : ℕ × ℕ → Sample Ω → LoopReading}
    (hp : ∀ᶠ ij in iteratedTail, ∀ᵐ z ∂Q.law t ij, (p ij z).bulk = diskBulk S (t ij.2) z)
    (hi : Tendsto (fun ij => a.atPair ij * ∫ z, (Q.series h a t ij z).cost ∂Q.law t ij)
      iteratedTail (𝓝 0)) :
    PressureControl iteratedTail (Q.law t) a.atPair p (Q.series h a t) := by
  refine ⟨?_, ?_, Eventually.of_forall fun ij => (Q.repair_finite h t ij (a.tiny ij.1)).2, hi⟩
  · exact hp.mono fun ij he => he.mono fun z hz =>
      hz.trans (Q.repair_bulk h t ij (a.tiny ij.1) z).symm
  exact a.admissible.mono fun ij hh => Q.repair_balance h t ij (a.tiny ij.1) hh

end UniqueCFT.Selection.AngularProbe
end
