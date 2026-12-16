module

public import UniqueCFT.Entropy.Pulse.FlatSeam
public import UniqueCFT.Entropy.Contact.Motion

/-!
# Global generation by a cut and its opposite

The flat pair generates the full local net by removal of a horizontal
line. Conjugate the comparison between the negative cut and the flat
pair to recover the same statement at every bounded profile. This
uses no irreducibility assumption on the ambient representation.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

theorem HorizontalRemoval.flat (hh : HorizontalRemoval N) (hl : Local N.alg) :
    N.alg univ ≤ join (N.cut 0) (N.cut 0).commutant := by
  have he : develop univ = univ := eq_univ_of_forall fun _ => subset_univ _
  rw [← he]
  apply hh 0 _ _ isOpen_univ
  intro z _ hn
  rcases hn.lt_or_gt with hs | hs
  · have hv : reflect (plane z) ∈ region (- (0 : Profile)) :=
      mem_region_of_bound (M := 0) (fun _ => by simp) (neg_pos.mpr hs) (neg_pos.mpr hs)
    exact ⟨opposite 0,isOpen_opposite _,hv,(hl.opposite_le _).trans (le_join_right _ _)⟩
  have hv : plane z ∈ region (0 : Profile) :=
    mem_region_of_bound (M := 0) (fun _ => le_rfl) hs hs
  exact ⟨_,isOpen_region _,hv,le_join_left _ _⟩

theorem HorizontalRemoval.generation (hh : HorizontalRemoval S.net) (D : CutData S)
    {g : Profile} {M : ℝ} (hg : Continuous g) (hm : ∀ x, |g x| ≤ M) :
    S.net.alg univ ≤ join (S.net.cut g) (S.net.cut g).commutant := by
  have hz := hh.flat D.locality
  have hm' : ∀ x, |(-g) x| ≤ M := fun x => by simpa only [Pi.neg_apply,abs_neg] using hm x
  have hu : join (S.net.cut (-g)) (S.net.cut (-g)).commutant ≤ S.net.alg univ := by
    rw [D.dual hg.neg (Subquadratic.of_bounded hm')]
    exact join_le.mpr ⟨S.net.mono (subset_univ _),S.net.mono (subset_univ _)⟩
  have h := conjugate_mono (S.flow g 1) (hu.trans hz)
  have he : conjugate (S.flow g 1) (S.net.cut (-g)) = S.net.cut 0 := by
    simpa using D.transport hg hm 1 (-g)
  have h₀ : conjugate (S.flow g 1) (S.net.cut 0) = S.net.cut g := by
    simpa using D.transport hg hm 1 0
  rw [conjugate_join, conjugate_join, ← conjugate_commutant, ← conjugate_commutant,
    he,h₀] at h
  exact hz.trans h

theorem HorizontalRemoval.first_pair (hh : HorizontalRemoval S.net) (D : CutData S)
    (s : Rails a L) (V : Set Point) :
    S.net.alg V ≤ join (S.net.alg s.upper) (S.net.alg (region s.g)) := by
  obtain ⟨M,hM⟩ := s.bounded_g
  have he : (S.net.cut s.g).commutant = S.net.alg s.upper := D.dual s.g_cont s.subquadratic_g
  have h := hh.generation D s.g_cont hM
  rw [he,join_comm] at h
  exact (S.net.mono (subset_univ V)).trans h

end UniqueCFT.Entropy.Pulse
end
