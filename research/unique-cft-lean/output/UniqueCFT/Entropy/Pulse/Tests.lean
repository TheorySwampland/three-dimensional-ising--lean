module

public import UniqueCFT.Entropy.Pulse.Inside
public import UniqueCFT.Entropy.Planar.Diagonal.Hull

/-! Diagonal matrix tests supported strictly inside a spacetime
measurement. Approximation on each bounded patch suffices. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} {V : Set Point}

theorem LocallyApproximable.tests (h : LocallyApproximable N V) (ho : IsOpen V) :
    Nonempty (CompactTests N V) := by
  obtain ⟨U,hU,hK,hi,he⟩ := exists_exhaustion N ho
  obtain ⟨A,hA,hm⟩ := exists_matrices_of_limitHull (S := fun n => N.alg (U n))
    (fun n => h _ (hU n) (hK n) (hi n)) (fun n => N.mono (subset_closure.trans (hi n))) he
  exact ⟨⟨A, hm, fun n => ⟨_, hK n, hi n, (hA n).trans (N.mono subset_closure)⟩⟩⟩

def constantTests (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))
    (R L k : ℝ) (i : Bool) : CompactTests N (constantArm R L k i) :=
  ((locallyApproximable_of_bounded N hm).tests (isOpen_arm _ _ _ _ _)).some

end UniqueCFT.Entropy.Pulse
end
