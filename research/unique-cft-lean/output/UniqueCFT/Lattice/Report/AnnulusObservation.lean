module

public import UniqueCFT.Lattice.Report.AnnulusCut
import UniqueCFT.Lattice.Transfer.Signed

/-! Open-shell observations for either orientation of two nested spin
records. Both reports are finite and are fixed at the chosen field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Annulus

open Filter QFTModel.Ising3D
open scoped Classical Topology

variable (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw) [NeBot (atField ν p μ)]
  {r s t U : ℝ}

/-- Increase the inner observation radius, keeping the remote spins
arbitrary within the prescribed outer shell. -/
theorem observes_inner (hr : 0 < r) (hs : r < s) (ht : s < t) (U : ℝ) :
    Observes ν p μ (core r) (zone t U) (core s) s := by
  obtain ⟨C, hc, hcut⟩ := exists_cut ν (hr.trans hs) ht
  refine observes_of_gap (zero_lt_one.trans_le hc) fun ε he => ?_
  obtain ⟨I, hI, W, hw, hr', h⟩ := exists_across ν p μ hr hs he
  refine ⟨I, hI, W, hw, hr', ?_⟩
  filter_upwards [h, hcut.filter_mono inf_le_left, atField_pos] with a ha hsep hp
  obtain ⟨H, hH, hh⟩ := hsep
  obtain ⟨h₁, S, hS, h₂, hg⟩ := ha
  have hi := core_mono hp hs.le
  have hu : zone r s a ⊆ core s a := Finset.sdiff_subset
  obtain ⟨hsep', ho, _⟩ := hh (core s a) (zone t U a) (Finset.Subset.refl _)
    (fun _ hj => (zone_outer hj).le)
  refine ⟨hi, h₁.mono hu, H, S, hS.mono hu, ?_, h₂, hsep', ho⟩
  exact hg _ _ _ (Finset.Subset.refl _) (fun i hi => (hH i hi).1)
    (hi.trans Finset.subset_union_left) Finset.subset_union_right
    (hu.trans Finset.subset_union_left)

/-- Decrease the starting radius of the exterior observation. The
interior cut is now the first endpoint of the Gaussian comparison. -/
theorem observes_outer (hr : 0 < r) (hs : r < s) (ht : s < t) (hu : t ≤ U) :
    Observes ν p μ (zone t U) (core r) (zone s U) t := by
  obtain ⟨C, hc, hcut⟩ := exists_cut ν hr hs
  refine observes_of_gap (zero_lt_one.trans_le hc) fun ε he => ?_
  obtain ⟨I, hI, W, hw, hr', h⟩ := exists_across ν p μ (hr.trans hs) ht he
  refine ⟨I, hI, W, hw, hr', ?_⟩
  filter_upwards [h, hcut.filter_mono inf_le_left, atField_pos] with a ha hsep hp
  obtain ⟨H, hH, hh⟩ := hsep
  obtain ⟨h₁, S, hS, h₂, hg⟩ := ha
  have hi : zone t U a ⊆ zone s U a :=
    Finset.sdiff_subset_sdiff (Finset.Subset.refl _) (core_mono hp ht.le)
  have hx : zone s t a ⊆ zone s U a :=
    Finset.sdiff_subset_sdiff (core_mono hp hu) (Finset.Subset.refl _)
  obtain ⟨hsep', _, ho, _⟩ := hh (core r a) (zone s U a) (Finset.Subset.refl _)
    (fun _ hj => (zone_outer hj).le)
  refine ⟨hi, h₁.mono hx, H, S, hS.mono hx, ?_, h₂, Transfer.reverse_separation hsep', ho⟩
  exact (hg _ _ _ (fun i hi => mem_core.mpr (hH i hi).2) (fun _ hj => (zone_outer hj).le)
    Finset.subset_union_right (hi.trans Finset.subset_union_left)
    (hx.trans Finset.subset_union_left)).symm

end UniqueCFT.Report.Annulus
end
