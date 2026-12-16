module

public import UniqueCFT.Entropy.Planar.Compact
public import UniqueCFT.Entropy.Pulse.Net
public import UniqueCFT.Geometry.Pulse.RailCap
public import UniqueCFT.Geometry.Pulse.RailTail

/-! A compact part of a planar development lies in the development
of one relatively compact subwindow. This gives interior matrix tests
on the disk, the remote truncations and the two common tails. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Pulse Geometry.Wedge Set Metric
open Sweep (PlanarLocal)

theorem isClosed_develop {U : Set ℂ} (h : IsClosed U) : IsClosed (develop U) := by
  have he : develop U = ⋂ z ∈ closedBall (0 : ℂ) 1,
      (fun p => position p + time p • z) ⁻¹' U :=
    Set.ext fun _ => by simp only [mem_develop, mem_iInter, mem_preimage]
  rw [he]
  exact isClosed_iInter fun z => isClosed_iInter fun _ => h.preimage (by fun_prop)

theorem interior_development {A : Set ℂ} (ho : IsOpen A) {K : Set Point}
    (hk : IsCompact K) (hs : K ⊆ develop A) :
    ∃ U : Set ℂ, IsOpen U ∧ IsCompact (closure U) ∧ closure U ⊆ A ∧ K ⊆ develop U := by
  let f : Point × ℂ → ℂ := fun x => position x.1 + time x.1 • x.2
  have hf : Continuous f := by unfold f; fun_prop
  let S := f '' (K ×ˢ closedBall 0 1)
  have hS : IsCompact S := (hk.prod (isCompact_closedBall _ _)).image hf
  have hi : S ⊆ A := by
    rintro _ ⟨⟨p,z⟩, ⟨hp,hz⟩, rfl⟩
    exact mem_develop.mp (hs hp) z hz
  obtain ⟨r, hr, ht⟩ := hS.exists_cthickening_subset_open ho hi
  have hb : closure (thickening r S) ⊆ cthickening r S :=
    closure_minimal (thickening_subset_cthickening _ _) isClosed_cthickening
  refine ⟨thickening r S, isOpen_thickening,
    hS.cthickening.of_isClosed_subset isClosed_closure hb, hb.trans ht, ?_⟩
  intro p hp
  exact mem_develop.mpr fun z hz =>
    self_subset_thickening hr _ ⟨(p,z), ⟨hp,hz⟩, rfl⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {N : Net H} (h : PlanarLocal (planeNet N))

include h

theorem compactTests_develop {A : Set ℂ} (ho : IsOpen A) :
    Nonempty (CompactTests N (develop A)) := by
  apply compactTests_of_inner (isOpen_develop ho)
  intro U _ hk hs
  obtain ⟨B, hb, hK, hB, hu⟩ := interior_development ho hk hs
  have h₁ := h.matrix B hb (hK.isBounded.subset subset_closure)
  rw [planeNet_open N hb] at h₁
  exact ⟨N.alg (develop B), develop (closure B), h₁,
    isCompact_of_isClosed_isBounded (isClosed_develop isClosed_closure) (bounded_develop hK.isBounded),
    develop_mono hB, N.mono (subset_closure.trans hu), N.mono (develop_mono subset_closure)⟩

theorem compactTests_disk (R : ℝ) : Nonempty (CompactTests N (disk R)) := by
  rw [← develop_ball]
  exact compactTests_develop h isOpen_ball

theorem compactTests_tails (a L : ℝ) : Nonempty (CompactTests N (tails a L)) :=
  compactTests_develop h (open_tailWindow a L)

theorem compactTests_remote (a : ℝ) (n : ℕ) : Nonempty (CompactTests N (remote a n)) :=
  compactTests_develop h (open_remoteWindow a n)

end UniqueCFT.Entropy.Pulse
end
