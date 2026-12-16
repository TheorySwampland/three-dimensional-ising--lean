module

public import UniqueCFT.Lattice.Narrow.Split
public import UniqueCFT.Lattice.PlaneCut
public import UniqueCFT.Lattice.PlaneMixedBound

/-!
# Cutting a finite measured record by a physical separator

Keep the points on the two sides of the separator outside an open band.
The combined inner and outer endpoints are now separated by the band
width. The original record has no geometric restriction.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.Separator

open UniqueCFT.Record Entropy
open scoped Classical

variable {P Q : Set ℂ} {D : ℝ} (s : Separator P Q D)
    (δ a : ℝ) (ω : Circle × ℂ) (W : Finset PlaneSite)

def leftSites : Finset PlaneSite :=
  W.filter fun i => a • Sweep.position ω i ∈ s.left Set.univ δ

def rightSites : Finset PlaneSite :=
  W.filter fun i => a • Sweep.position ω i ∈ s.right Set.univ δ

def bandSites : Finset PlaneSite :=
  W.filter fun i => a • Sweep.position ω i ∈ Metric.thickening δ (frontier s.region)

theorem sites_union :
    s.leftSites δ a ω W ∪ s.rightSites δ a ω W ∪ s.bandSites δ a ω W = W := by
  ext i
  simp only [leftSites, rightSites, bandSites, Finset.mem_union, Finset.mem_filter, left, right,
    kept, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_univ]
  tauto

theorem sites_split :
    Disjoint (s.leftSites δ a ω W ∪ s.rightSites δ a ω W) (s.bandSites δ a ω W) := by
  apply Finset.disjoint_left.mpr
  intro i hi h
  have hb := (Finset.mem_filter.mp h).2
  rcases Finset.mem_union.mp hi with hl | hr
  · exact (Finset.mem_filter.mp hl).2.1.2 hb
  · exact (Finset.mem_filter.mp hr).2.1.2 hb

theorem sites_disjoint : Disjoint (s.leftSites δ a ω W) (s.rightSites δ a ω W) :=
  Finset.disjoint_left.mpr fun _ hl hr => Set.disjoint_left.mp (s.disjoint Set.univ δ)
    (Finset.mem_filter.mp hl).2 (Finset.mem_filter.mp hr).2

variable {δ a ω W} {A B : Finset PlaneSite}

theorem recordCut (hA : ∀ i ∈ A, a • Sweep.position ω i ∈ P)
    (hB : ∀ j ∈ B, a • Sweep.position ω j ∈ Q) (hWA : Disjoint W A) (hWB : Disjoint W B)
    (δ : ℝ) :
    RecordCut (frontier s.region) D δ a ω W A B (s.leftSites δ a ω W)
      (s.rightSites δ a ω W) (s.bandSites δ a ω W) where
  union := s.sites_union δ a ω W
  split := s.sites_split δ a ω W
  left := hWA
  right := hWB
  ends := Finset.disjoint_left.mpr fun _ ha hb => s.outside (hB _ hb) (s.inside (hA _ ha))
  band _ hi := (Finset.mem_filter.mp hi).2
  far j hj := s.buffer _ ((Finset.mem_union.mp hj).imp (hA j) (hB j))

theorem planeSeparated (W : Finset PlaneSite)
    (hA : ∀ i ∈ A, a • Sweep.position ω i ∈ P)
    (hB : ∀ j ∈ B, a • Sweep.position ω j ∈ Q) (hδ : 0 < δ) (hr : δ ≤ D) :
    PlaneSeparated (Metric.diam s.region) δ a ω
      (A ∪ s.leftSites δ a ω W) (B ∪ s.rightSites δ a ω W) := by
  have hx (i : PlaneSite) (hi : i ∈ A ∪ s.leftSites δ a ω W) :
      a • Sweep.position ω i ∈ P ∪ s.left Set.univ δ :=
    (Finset.mem_union.mp hi).imp (hA i) (fun h : i ∈ s.leftSites δ a ω W => (Finset.mem_filter.mp h).2)
  have hm (i : PlaneSite) (hi : i ∈ A ∪ s.leftSites δ a ω W) :
      a • Sweep.position ω i ∈ s.region :=
    (hx i hi).elim (fun h => s.inside h) (fun h => h.2)
  constructor
  · exact fun i hi j hj => Metric.dist_le_diam_of_mem s.bounded (hm i hi) (hm j hj)
  · intro i hi j hj
    rw [dist_comm]
    exact s.separated Set.univ hδ hr (hx i hi)
      ((Finset.mem_union.mp hj).imp (hB j) (fun h : j ∈ s.rightSites δ a ω W => (Finset.mem_filter.mp h).2))

end UniqueCFT.Narrow.Separator
end
