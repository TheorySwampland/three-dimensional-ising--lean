module

public import UniqueCFT.Geometry.Wedge.Net
public import UniqueCFT.Entropy.Planar.Diagonal.Approx
import Mathlib.Topology.Compactness.SigmaCompact

/-! Exhaust any open spacetime region by relatively compact subregions
of the same net. The generation hypothesis is used only for the limiting
region and does not involve either the pulse schedule or its length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge PulseWord.Algebra Set Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : Net H) {V : Set Point}

/-- The net is generated, in the bounded strong-star sense, on an
exhaustion by open regions whose closures stay inside the target. -/
theorem exists_exhaustion (hV : IsOpen V) :
    ∃ U : ℕ → Set Point,
      (∀ n, IsOpen (U n)) ∧ (∀ n, IsCompact (closure (U n))) ∧
      (∀ n, closure (U n) ⊆ V) ∧ N.alg V ≤ limitHull (fun n => N.alg (U n)) := by
  have : LocallyCompactSpace V := hV.locallyCompactSpace
  let K := CompactExhaustion.choice V
  let U := fun n => Subtype.val '' interior (K n)
  have hu (n : ℕ) : IsOpen (U n) := hV.isOpenMap_subtypeVal _ isOpen_interior
  have hk (n : ℕ) : IsCompact (Subtype.val '' K n) :=
    (K.isCompact n).image continuous_subtypeVal
  have hi (n : ℕ) : closure (U n) ⊆ Subtype.val '' K n :=
    closure_minimal (image_mono interior_subset) (hk n).isClosed
  have hs (n : ℕ) : closure (U n) ⊆ V := by
    intro p hp
    obtain ⟨x, _, rfl⟩ := hi n hp
    exact x.property
  refine ⟨U, hu, fun n => (hk n).of_isClosed_subset isClosed_closure (hi n), hs, ?_⟩
  apply N.generate _ _ hV
  intro p hp
  obtain ⟨n, hn⟩ := K.exists_mem ⟨p,hp⟩
  refine ⟨U (n+1), hu _, ⟨⟨p,hp⟩, K.subset_interior_succ _ hn, rfl⟩, ?_⟩
  exact limitHull.eventual ((eventually_ge_atTop (n+1)).mono
    fun _ h => N.mono (image_mono (interior_mono (K.subset h))))

/-- Only subregions with closure in the open set will be used. -/
def LocallyApproximable (N : Net H) (V : Set Point) : Prop :=
  ∀ U : Set Point, IsOpen U → IsCompact (closure U) → closure U ⊆ V → Approximable (N.alg U)

theorem locallyApproximable_of_bounded
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U)) :
    LocallyApproximable N V :=
  fun U hU hK _ => hm U hU (hK.isBounded.subset subset_closure)

end UniqueCFT.Entropy.Pulse
end
