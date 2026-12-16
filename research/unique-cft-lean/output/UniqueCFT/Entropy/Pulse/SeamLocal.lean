module

public import UniqueCFT.Entropy.Pulse.SeamSplit

/-! Localized version of seam recovery with an arbitrary target algebra.
Only the available tests inside the outer window and an open annulus
are used. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

variable {A : Set ℂ} {b c : ℝ} {T : VonNeumannAlgebra H}

theorem SeamWindow.repair_of_annulus (w : SeamWindow s F b c A)
    (D : CutData S) (hp : Propagates S.net) (hh : HorizontalRemoval S.net)
    (h : Pushes S.net F) (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hsp : TypeI.AnnularSplit (chartNet S.net F)) (ho : IsOpen A)
    (hU : S.net.alg (s.upper ∩ F '' develop A) ≤ T)
    (hV : S.net.alg (region s.g ∩ F '' develop A) ≤ T)
    (hr : S.net.alg (F '' develop (A \ closure w.hole)) ≤ T) :
    chartNet S.net F w.test ≤ T := by
  obtain ⟨Q,⟨e⟩,he⟩ := hsp ho w.first w.second w.third
  have hb : chartNet S.net F w.inner ≤ chartNet S.net F w.test :=
    S.net.mono (image_mono (develop_mono w.second.subset))
  have ht : T.commutant ≤ join (chartNet S.net F w.inner) Q.commutant :=
    (anti hr).trans he
  have hi := image_mono (f := F) (develop_mono w.third.subset)
  have hv := h.center_of_tests D.locality hp hF (isOpen_develop w.second.isOpen)
    (compact_develop w.second.compact) (develop_mono subset_closure)
    (isOpen_develop w.third.isOpen) w.causal w.edge
    ((S.net.mono (inter_subset_inter Subset.rfl hi)).trans hU)
    ((S.net.mono (inter_subset_inter Subset.rfl hi)).trans hV)
  exact e.recover hb ht (hv.trans (anti (hh.first_pair D s _)))

theorem SeamWindow.local_cover (w : SeamWindow s F b c A)
    (ht : chartNet N F w.test ≤ T) :
    ∀ x ∈ Icc b c, (0,x,s.g x) ∈ N.localRegion T := by
  intro x hx
  exact ⟨_,F.isOpenMap _ (isOpen_develop w.third.isOpen),
    ⟨_,develop_mono (w.first.subset.trans w.second.subset) (w.projection x hx),
      F.apply_symm_apply _⟩,ht⟩

end UniqueCFT.Entropy.Pulse
end
