module

public import UniqueCFT.Entropy.Pulse.SliceJoin
public import UniqueCFT.Geometry.Pulse.RailFlat

/-!
# Reduction to a compact seam

On each horizontal tail the planar line-removal property suffices.
Only the compact segment containing the deformation needs a separate
argument. Either seam can be treated in its own orientation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a b c L : ℝ} {s : Rails a L}

def HorizontalRemoval (N : Net H) : Prop :=
  ∀ (t : ℝ) (A : Set ℂ) (T : VonNeumannAlgebra H), IsOpen A →
    (∀ z ∈ A, z.im ≠ t → plane z ∈ N.localRegion T) → N.alg (develop A) ≤ T

theorem HorizontalRemoval.full (h : HorizontalRemoval N) {t : ℝ} {A : Set ℂ} {V : Set Point}
    (ha : IsOpen A) (hv : IsOpen V) (he : ∀ z ∈ A, z.im ≠ t → plane z ∈ V)
    {z : ℂ} (hz : z ∈ A) : plane z ∈ N.localRegion (N.alg V) := by
  have hp : plane z ∈ develop A := by
    change z ∈ plane ⁻¹' develop A
    rwa [plane_develop]
  exact ⟨_,isOpen_develop ha,hp,h t A _ ha fun x hx hne =>
    ⟨_,hv,he x hx hne,le_rfl⟩⟩

theorem Propagates.upper_of_compact (h : Propagates N) (hh : HorizontalRemoval N)
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0)
    (he : ∀ x ∈ Icc b c, (0,x,s.g x) ∈ N.localRegion (N.alg (s.channel ∪ s.upper))) :
    N.alg s.lowerInterior ≤ N.alg (s.channel ∪ s.upper) := by
  apply h.upper hs
  intro x
  by_cases hx : x ∈ Icc b c
  · exact he x hx
  obtain ⟨A,ho,hp,ht⟩ := Rails.flat_upper hs hf hx
  rw [hf x hx]
  exact hh.full ho (s.open_channel.union s.open_upper) ht hp

theorem Propagates.lower_of_compact (h : Propagates N) (hh : HorizontalRemoval N)
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.k y = a)
    (he : ∀ x ∈ Icc b c, (a,x,s.k x) ∈ N.localRegion (N.alg (s.channel ∪ s.lower))) :
    N.alg (region s.g) ≤ N.alg (s.channel ∪ s.lower) := by
  apply h.lower hs
  intro x
  by_cases hx : x ∈ Icc b c
  · exact he x hx
  obtain ⟨A,ho,hp,ht⟩ := Rails.flat_lower hs hf hx
  rw [hf x hx]
  exact hh.full ho (s.open_channel.union s.open_lower) ht hp

theorem Propagates.rejoin_of_compact (h : Propagates S.net) (D : CutData S)
    (hh : HorizontalRemoval S.net)
    (he : ∀ s : Rails a L, s.Guarded → ∃ b c : ℝ, (∀ y, y ∉ Icc b c → s.g y = 0) ∧
      ∀ x ∈ Icc b c, (0,x,s.g x) ∈ S.net.localRegion (S.net.alg (s.channel ∪ s.upper)))
    {i j : Rails.GuardedPair a L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧ join T (S.net.alg j.val.upper) =
      (S.net.alg i.val.lower).commutant := by
  refine guarded_rejoin D ?_ hij
  intro s hs
  obtain ⟨b,c,hf,ht⟩ := he s hs
  exact h.upper_of_compact hh hs hf ht

end UniqueCFT.Entropy.Pulse
end
