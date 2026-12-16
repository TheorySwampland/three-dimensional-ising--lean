module

public import UniqueCFT.Geometry.Pulse.DevelopBasis
public import UniqueCFT.Geometry.Wedge.Net

/-! The maximal open region whose local operators lie in a fixed
algebra. Disk tests on a continuous image of the initial plane reduce
to membership of the corresponding points in this region. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge.Net

open Pulse Set Metric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Net H) (T : VonNeumannAlgebra H)

/-- Points with an open neighborhood represented in T. -/
def localRegion : Set Point := {p | ∃ U : Set Point, IsOpen U ∧ p ∈ U ∧ N.alg U ≤ T}

theorem isOpen_localRegion : IsOpen (N.localRegion T) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro p ⟨U, ho, hp, ht⟩
  exact ⟨U, fun _ h => ⟨U, ho, h, ht⟩, ho, hp⟩

theorem localRegion_le : N.alg (N.localRegion T) ≤ T :=
  N.generate _ _ (N.isOpen_localRegion T) (fun _ h => h)

theorem localRegion_iff {U : Set Point} (ho : IsOpen U) :
    U ⊆ N.localRegion T ↔ N.alg U ≤ T :=
  ⟨fun hs => (N.mono hs).trans (N.localRegion_le T), fun ht _ hp => ⟨U, ho, hp, ht⟩⟩

theorem mem_localRegion_of_open {U : Set Point} (ho : IsOpen U) (ht : N.alg U ≤ T) :
    U ⊆ N.localRegion T :=
  (N.localRegion_iff T ho).mpr ht

theorem localRegion_develop {z : ℂ} {f : Point → Point} (hf : Continuous f)
    (hz : f (plane z) ∈ N.localRegion T) :
    ∃ r : ℝ, 0 < r ∧ N.alg (f '' develop (ball z r)) ≤ T := by
  obtain ⟨r, hr, hs⟩ := exists_small_image_develop hf (N.isOpen_localRegion T) hz
  exact ⟨r, hr, (N.mono hs).trans (N.localRegion_le T)⟩

end UniqueCFT.Geometry.Wedge.Net
end
