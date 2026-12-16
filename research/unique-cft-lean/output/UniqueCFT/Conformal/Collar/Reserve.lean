module

public import UniqueCFT.Conformal.Notch.Reserve

/-! Every bounded open planar window is an admissible spatial test.
Any boundary point of the window is spacelike to all points of its
development. There is no smoothness or connectedness hypothesis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve

open Geometry.Wedge Geometry.Pulse PulseWord.Algebra Pulse Set
open UniqueCFT.Modular.Inclusion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : Set ℂ}

theorem bounded_test (G : Ground H) (hl : PlanarLocal (planeNet G.net))
    (ho : IsOpen A) (hb : Bornology.IsBounded A) :
    (spatialGain G.vacuum).test (planeNet G.net A) := by
  have ht := (compactTests_develop hl ho).some
  rcases A.eq_empty_or_nonempty with he | hn
  · have hz : develop A = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro p hp
      have hm := (show shadow p ⊆ A from hp) (foot_mem p)
      rw [he] at hm
      exact hm
    rw [planeNet_open _ ho,hz]
    rw [hz] at ht
    exact ht.empty _
  have hm := hb.isCompact_closure.ne_univ
  have he := (Notch.plane_cyclic G _ isClosed_closure.isOpen_compl
    (nonempty_compl.mpr hm)).mono
      (hl.locality (show Disjoint (closure A)ᶜ A from disjoint_compl_left.mono_right subset_closure))
  have hne : A ≠ univ := fun he => hm (by rw [he,closure_univ])
  obtain ⟨z,hz⟩ := nonempty_frontier_iff.mpr ⟨hn,hne⟩
  rw [frontier,ho.interior_eq] at hz
  have hp : plane z ∈ closure (develop A) := by
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_plane
      (mem_image_of_mem plane hz.1))
    rw [image_subset_iff,plane_develop]
  rw [planeNet_open _ ho] at he ⊢
  refine ht.test_of_rim G.locality G.cyclic (isOpen_develop ho) he hp ?_
  intro p h
  exact spacelike_develop disjoint_compl_right h
    (show z ∈ plane ⁻¹' develop Aᶜ by rw [plane_develop]; exact hz.2)

end UniqueCFT.Entropy.Sweep.Curve
end
