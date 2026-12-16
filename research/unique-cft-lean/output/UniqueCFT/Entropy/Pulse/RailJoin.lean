module

public import UniqueCFT.Geometry.Pulse.RailDual
public import UniqueCFT.Geometry.Pulse.RailGuard
public import UniqueCFT.Entropy.WordAlgebra

/-!
# Rejoining a rail along the middle open region

Exact duality identifies the target of the gluing. Open generation
reduces the remaining inclusion to propagation from the two sides of
one seam. The mixed comparison stays in the guarded family.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {a L : ℝ}

theorem alg_union (N : Net H) {A B : Set Point} (ha : IsOpen A) (hb : IsOpen B) :
    N.alg (A ∪ B) = join (N.alg A) (N.alg B) := by
  refine le_antisymm (N.generate _ _ (ha.union hb) ?_)
    (join_le.mpr ⟨N.mono subset_union_left, N.mono subset_union_right⟩)
  intro p hp
  rcases hp with h | h
  · exact ⟨_, ha, h, le_join_left _ _⟩
  · exact ⟨_, hb, h, le_join_right _ _⟩

theorem rejoin_upper (D : CutData S) (s : Rails a L)
    (h : S.net.alg s.lowerInterior ≤ S.net.alg (s.channel ∪ s.upper)) :
    Apart (S.net.alg s.channel) (S.net.alg s.upper) ∧
      join (S.net.alg s.channel) (S.net.alg s.upper) = (S.net.alg s.lower).commutant := by
  rw [s.lower_dual D, ← alg_union _ s.open_channel s.open_upper]
  exact ⟨D.locality _ _ s.open_upper s.open_channel (fun _ hp _ hq => Rails.upper_channel hp hq),
    le_antisymm (S.net.mono (union_subset inter_subset_right s.upper_inside)) h⟩

theorem rejoin_lower (D : CutData S) (s : Rails a L)
    (h : S.net.alg (region s.g) ≤ S.net.alg (s.channel ∪ s.lower)) :
    Apart (S.net.alg s.channel) (S.net.alg s.lower) ∧
      join (S.net.alg s.channel) (S.net.alg s.lower) = (S.net.alg s.upper).commutant := by
  rw [s.upper_dual D, ← alg_union _ s.open_channel s.open_lower]
  exact ⟨D.locality _ _ s.open_lower s.open_channel (fun _ hp _ hq => Rails.lower_channel hp hq),
    le_antisymm (S.net.mono (union_subset inter_subset_left s.lower_inside)) h⟩

theorem guarded_rejoin (D : CutData S)
    (h : ∀ s : Rails a L, s.Guarded →
      S.net.alg s.lowerInterior ≤ S.net.alg (s.channel ∪ s.upper))
    {i j : Rails.GuardedPair a L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant := by
  have he := i.property.mixed j.property hij
  exact ⟨_, rejoin_upper D _ (h _ he)⟩

end UniqueCFT.Entropy.Pulse
end
