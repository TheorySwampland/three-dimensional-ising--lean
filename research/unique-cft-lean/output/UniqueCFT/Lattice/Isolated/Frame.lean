module

public import UniqueCFT.Lattice.Isolated.Removal
public import UniqueCFT.Lattice.Isolated.Inner

/-! Sampling nested deletions in a common angular and spatial frame.
The weak and strong comparisons may truncate their exteriors at
different radii. All finite-index identities are pointwise. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Isolated

open Entropy Entropy.Sweep Entropy.Isolated ContactTransfer
open QFTModel.Ising3D MeasureTheory Metric Set

variable (ν : CriticalState) {A B X : Set ℂ} {N : ℕ → ℝ} {n : ℕ}

def frame (ν : CriticalState) (A B X : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  deletion ν (sites ω A) (sites ω B) (sites ω X)

theorem integrable_frame (ha : Window A) (hb : Window B) (hx : Window X) :
    Integrable (frame ν A B X) law := by
  let S := planeEntropy ν
  have h := ((integrable_sites S ha).sub (integrable_sites S (ha.sdiff hx))).sub
    ((integrable_sites S hb).sub (integrable_sites S (hb.sdiff hx)))
  unfold frame deletion
  simpa only [sites_sdiff ha.bounded hx.bounded,sites_sdiff hb.bounded hx.bounded,
    Pi.sub_def,S] using h

theorem frame_average (ha : Window A) (hb : Window B) (hx : Window X) :
    (∫ ω, frame ν A B X ω ∂law) =
      eraseCost (planeEntropy ν) A X - eraseCost (planeEntropy ν) B X := by
  let S := planeEntropy ν
  have hA := integrable_sites S ha
  have hB := integrable_sites S hb
  have hAX := integrable_sites S (ha.sdiff hx)
  have hBX := integrable_sites S (hb.sdiff hx)
  unfold eraseCost Sweep.average
  rw [← integral_sub hA hAX, ← integral_sub hB hBX]
  simpa only [frame,deletion,sites_sdiff ha.bounded hx.bounded,sites_sdiff hb.bounded hx.bounded,
    Pi.sub_def,S] using integral_sub (hA.sub hAX) (hB.sub hBX)

theorem frame_nonneg (ha : Window A) (hb : Window B) (hi : X ⊆ A) (hj : A ⊆ B)
    (ω : Circle × ℂ) : 0 ≤ frame ν A B X ω :=
  deletion_nonneg ν (sites_mono ha.bounded hi ω) (sites_mono hb.bounded hj ω)

/-- A clipped annulus in the second slot consists exactly of all sites
in the sampling disk outside the excluded region. -/
theorem annulus_cost {t L : ℝ} (ht : 0 < t) (hb : Window B) (hx : X ⊆ B)
    (ω : Circle × ℂ) :
    (pair (magnify t X) (magnify t (ball 0 L \ B)) ω).cost ν =
      cmi (planeEntropy ν) (sites ω (magnify t X)) ∅
        (sites ω (magnify t (ball 0 L)) \ sites ω (magnify t B)) := by
  have he : magnify t (ball 0 L \ B) = magnify t (ball 0 L) \ magnify t B := by
    ext z
    simp only [mem_magnify_iff ht,mem_sdiff]
  have hs := sites_mono (hb.magnify ht).bounded (image_mono (f := fun z => t • z) hx) ω
  have hd : Disjoint (sites ω (magnify t (ball 0 L)) \ sites ω (magnify t B))
      (sites ω (magnify t X)) := disjoint_sdiff_self_left.mono_right hs
  simp only [he,StripWindow.Pair.cost,pair,sites_sdiff ((window_ball 0 L).magnify ht).bounded
    (hb.magnify ht).bounded,Finset.sdiff_eq_self_of_disjoint hd]

theorem frame_bound (hn : 0 < N n) (ha : Window A) (hb : Window B)
    (hi : X ⊆ A) (hj : A ⊆ B) {L : ℝ} (hL : B ⊆ ball 0 L) (ω : Circle × ℂ) :
    (innerPair X A N ω n).cost ν -
      (pair (magnify (N n) X) (magnify (N n) (ball 0 L \ B)) ω).cost ν -
      (planeEntropy ν (sites ω (magnify (N n) B)) +
        planeEntropy ν (sites ω (magnify (N n) (ball 0 L))) -
        planeEntropy ν (sites ω (magnify (N n) (ball 0 L)) \ sites ω (magnify (N n) B))) ≤
    frame ν (magnify (N n) A) (magnify (N n) B) (magnify (N n) X) ω := by
  rw [innerPair,annulus_cost ν hn ha hi,annulus_cost ν hn hb (hi.trans hj)]
  exact compare_deletion ν (sites_mono (ha.magnify hn).bounded (image_mono hi) ω)
    (sites_mono (hb.magnify hn).bounded (image_mono hj) ω) disjoint_sdiff_self_left
    (sites_mono ((window_ball 0 L).magnify hn).bounded (image_mono hL) ω)

end UniqueCFT.Isolated
end
