module

public import UniqueCFT.Entropy.Pulse.TiltWindow
public import UniqueCFT.Entropy.Pulse.TiltTest
import Mathlib.Tactic.Linarith

/-!
# Local repair of a compact change of null cut

The prescribed physical neighborhood needs only contain the vertical
panel ending at the changed profile. Both test and annulus windows are
chosen inside it. Only ordinary unitary motions enter the argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {b c d : ℝ} {T : VonNeumannAlgebra H} {U : Set Point}

theorem repair_bounded_panel (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0) (hd : ∀ x, d ≤ s.g x)
    (ho : IsOpen U) (hu : ∀ x ∈ Icc b c, ∀ u ∈ Icc d (s.g x), (0,x,u) ∈ U)
    (hU : S.net.alg (s.upper ∩ U) ≤ T) (hV : S.net.alg (region s.g ∩ U) ≤ T) :
    ∀ x ∈ Icc b c, (0,x,s.g x) ∈ S.net.localRegion T := by
  obtain ⟨t,ht⟩ := hs.window_scale hd ho hu
  obtain ⟨r,hr,M,hv,hA⟩ := ht.exists
  obtain ⟨w⟩ := tiltWindow_exists (b := b) (c := c) hs hr hd hv
  obtain ⟨f,he,hw⟩ := tiltWindow_outer hs hr hd hv hA
  have h := tilt_pushes S hr d
  have hs' := tilt_spacelike hr d
  have h₁ := s.open_strip b c d r (2*t)
  have h₂ : 2*t < 4*t := by linarith only [hv.pos]
  have hi := (image_mono (f := tilt hr d) (develop_mono (subset_closure.trans
    (s.strip_nested b c d r h₂)))).trans hA
  exact w.local_cover (w.repair_of_annulus D hp hh h hs' (tilt_annular (S := S) hsp hr d) h₁
    ((S.net.mono (inter_subset_inter Subset.rfl hi)).trans hU)
    ((S.net.mono (inter_subset_inter Subset.rfl hi)).trans hV)
    (h.local_annulus hs' hp hh hf ho hU hV h₁ he hw w.projection))

theorem repair_panel (D : CutData S) (hp : Propagates S.net)
    (hh : HorizontalRemoval S.net) (hsp : TypeI.AnnularSplit (planeNet S.net))
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0)
    (ho : IsOpen U) (hu : ∀ x ∈ Icc b c, ∀ u, u ≤ s.g x → (0,x,u) ∈ U)
    (hU : S.net.alg (s.upper ∩ U) ≤ T) (hV : S.net.alg (region s.g ∩ U) ≤ T) :
    ∀ x ∈ Icc b c, (0,x,s.g x) ∈ S.net.localRegion T := by
  obtain ⟨M,hM⟩ := s.bounded_g
  exact repair_bounded_panel D hp hh hsp hs hf (fun x => (abs_le.mp (hM x)).1)
    ho (fun x hx u h => hu x hx u h.2) hU hV

end UniqueCFT.Entropy.Pulse
end
