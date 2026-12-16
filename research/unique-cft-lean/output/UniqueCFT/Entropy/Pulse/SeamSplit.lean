module

public import UniqueCFT.Entropy.Pulse.SeamWindow
public import UniqueCFT.Entropy.Pulse.SeamAnnulus
public import UniqueCFT.Entropy.Pulse.SeamCenter

/-!
# Repairing the compact part of a Lipschitz seam

A thick annular commutant estimate with a split inclusion localizes
the matrix coefficients to the inner development. The tests in the
outer development are sufficient on both sides, since the two sides
generate the global algebra. This argument uses no charge estimate.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : System H} {N : Net H} {a L : ℝ} {s : Rails a L} {F : Point ≃ₜ Point}

/-- Measurements in the planar coordinates of an inertial chart. -/
def chartNet (N : Net H) (F : Point ≃ₜ Point) (U : Set ℂ) :=
  N.alg (F '' develop U)

variable {A : Set ℂ} {b c : ℝ}

theorem SeamWindow.repair (w : SeamWindow s F b c A)
    (D : CutData S) (hp : Propagates S.net) (hh : HorizontalRemoval S.net)
    (h : Pushes S.net F) (hF : ∀ p q, spacelike (F p) (F q) ↔ spacelike p q)
    (hsp : TypeI.AnnularSplit (chartNet S.net F))
    (ho : IsOpen A) (ha : F '' develop A ⊆ s.lowerInterior)
    (hs : s.Guarded) (hf : ∀ y, y ∉ Icc b c → s.g y = 0) :
    chartNet S.net F w.test ≤ S.net.alg (s.channel ∪ s.upper) := by
  obtain ⟨Q,⟨e⟩,he⟩ := hsp ho w.first w.second w.third
  have hb : chartNet S.net F w.inner ≤ chartNet S.net F w.test :=
    S.net.mono (image_mono (develop_mono w.second.subset))
  have ht : (S.net.alg (s.channel ∪ s.upper)).commutant ≤
      join (chartNet S.net F w.inner) Q.commutant :=
    (anti (h.annulus hF hp hh hs hf ho ha w.projection)).trans he
  have hv := h.center D.locality hp hF (isOpen_develop w.second.isOpen)
    (compact_develop w.second.compact) (develop_mono subset_closure)
    (isOpen_develop w.third.isOpen) w.causal w.edge
    ((image_mono (develop_mono w.third.subset)).trans ha)
  exact e.recover hb ht (hv.trans (anti (hh.first_pair D s _)))

theorem SeamWindow.cover (w : SeamWindow s F b c A)
    (ht : chartNet N F w.test ≤ N.alg (s.channel ∪ s.upper)) :
    ∀ x ∈ Icc b c, (0,x,s.g x) ∈ N.localRegion (N.alg (s.channel ∪ s.upper)) := by
  intro x hx
  refine ⟨_,F.isOpenMap _ (isOpen_develop w.third.isOpen),?_,ht⟩
  exact ⟨_,develop_mono (w.first.subset.trans w.second.subset) (w.projection x hx),
    F.apply_symm_apply _⟩

/-- The only chart-dependent hypotheses are covariance of inclusion
and the planar annular split. -/
theorem seam_rejoin (D : CutData S) (hp : Propagates S.net) (hh : HorizontalRemoval S.net)
    (h : ∀ (r : ℝ) (hr : 0 < r) (d : ℝ), Pushes S.net (seamFrame a hr d))
    (hsp : ∀ (r : ℝ) (hr : 0 < r) (d : ℝ),
      TypeI.AnnularSplit (chartNet S.net (seamFrame a hr d)))
    {i j : Rails.GuardedPair a L} (hij : i ≤ j) :
    ∃ T, Apart T (S.net.alg j.val.upper) ∧
      join T (S.net.alg j.val.upper) = (S.net.alg i.val.lower).commutant := by
  refine hp.rejoin_of_compact D hh ?_ hij
  intro s hs
  obtain ⟨r,hr,d,A,ho,he,ha⟩ := hs.edge_frame
  obtain ⟨w⟩ := seamWindow (b := 0) (c := L) hs hr ho he
  have hf : ∀ y, y ∉ Icc 0 L → s.g y = 0 :=
    fun y hy => s.g_out y fun hx => hy (Ioo_subset_Icc_self hx)
  exact ⟨0,L,hf,w.cover (w.repair D hp hh (h r hr d)
    (seamFrame_spacelike a hr d) (hsp r hr d) ho ha hs hf)⟩

end UniqueCFT.Entropy.Pulse
end
