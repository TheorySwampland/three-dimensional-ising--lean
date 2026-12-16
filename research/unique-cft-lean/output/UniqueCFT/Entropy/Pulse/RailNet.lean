module

public import UniqueCFT.Geometry.Pulse.RailCap
public import UniqueCFT.Entropy.Pulse.Signed
public import UniqueCFT.Entropy.Pulse.Reserve

/-!
The exterior regions, with their common cap, define an ordered family
of measurements on a single net. Approximation is needed only on
bounded open subregions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Metric Set

open PulseWord.Algebra TopologicalSpace
open scoped ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (N : Net H)
    (hl : Local N.alg)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))


include hm in
theorem approximable_open {V : Set Point} (ho : IsOpen V) : Approximable (N.alg V) := by
  obtain ⟨t⟩ := (locallyApproximable_of_bounded N hm).tests ho
  exact ⟨t.seq, t.matrices⟩

/-- Both exterior measurements increase in the order of the rail pairs. -/
def railData (a L : ℝ) : RailData H (Rails a L) where
  upper s := N.alg s.upper
  lower s := N.alg s.lower
  cap := N.alg (tails a L)
  upper_mono _ _ h := N.mono (Rails.upper_mono h)
  lower_mono _ _ h := N.mono (Rails.lower_mono h)
  common s t := s.common t
  apart s := hl _ _ s.open_lower s.open_upper
    (fun _ hp _ hq => space_symm (Rails.apart hq hp))
  upper_cap s := hl _ _ (open_tails _ _) s.open_upper
    (fun _ hp _ hq => space_symm (Rails.upper_tails hq hp))
  lower_cap s := hl _ _ (open_tails _ _) s.open_lower
    (fun _ hp _ hq => space_symm (Rails.lower_tails hq hp))
  upper_test s := approximable_open N hm s.open_upper
  lower_test s := approximable_open N hm s.open_lower
  cap_test := approximable_open N hm (open_tails _ _)


end UniqueCFT.Entropy.Pulse
end
