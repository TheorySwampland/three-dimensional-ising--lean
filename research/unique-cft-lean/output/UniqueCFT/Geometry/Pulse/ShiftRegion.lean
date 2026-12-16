module

public import UniqueCFT.Geometry.Pulse.DevelopAlgebra
public import UniqueCFT.Geometry.Wedge.Translation

/-! The maximal open region of a local algebra commutes with spatial
and temporal translations. Only isotony and the action on open sets
are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Wedge

open Set

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : Translation H} {N : Net H} {U V : Set Point}

theorem shifted_cancel (a : Point) (U : Set Point) : shifted (-a) (shifted a U) = U := by
  ext p
  simp [shifted, add_assoc]

namespace Translation.Covariant

theorem shifted_mono (h : T.Covariant N.alg) (a : Point) (hle : N.alg U ≤ N.alg V) :
    N.alg (shifted a U) ≤ N.alg (shifted a V) :=
  fun B hB => (h a V B).mpr (hle ((h a U B).mp hB))

theorem shifted_le_iff (h : T.Covariant N.alg) (a : Point) :
    N.alg (shifted a U) ≤ N.alg (shifted a V) ↔ N.alg U ≤ N.alg V := by
  refine ⟨fun ht => ?_, h.shifted_mono a⟩
  simpa only [shifted_cancel] using h.shifted_mono (-a) ht

theorem localRegion_shifted (h : T.Covariant N.alg) (a : Point) (V : Set Point) :
    N.localRegion (N.alg (shifted a V)) = shifted a (N.localRegion (N.alg V)) := by
  ext p
  constructor
  · rintro ⟨U, ho, hp, ht⟩
    have he := h.shifted_mono (-a) ht
    rw [shifted_cancel] at he
    refine ⟨_, isOpen_shifted ho (-a), ?_, he⟩
    change p + a + -a ∈ U
    simpa only [add_neg_cancel_right] using hp
  · rintro ⟨U, ho, hp, ht⟩
    exact ⟨_, isOpen_shifted ho a, hp, h.shifted_mono a ht⟩

end Translation.Covariant
end UniqueCFT.Geometry.Wedge
end
