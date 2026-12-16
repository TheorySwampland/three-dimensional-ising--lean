module

public import UniqueCFT.Lattice.Strip.Window.OddsRegular
public import UniqueCFT.Lattice.Planar.Patch
import Mathlib.Tactic.Linarith

/-! Actual planar observations of a local update. The core and its
reference ring have finite records at each mesh. The exterior can be
truncated by any finite set, without requiring a uniform bound on its
diameter or the number of recorded spins. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Narrow Set Filter Metric Bornology QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory

namespace StripWindow.Likelihood

variable {a : ℕ → ℝ} {S T : ℕ → Finset PlaneSite} {U : Set ℂ}

/-- Lattice sites in a given physical region with no change of frame. -/
def regionSites (ha : IsVanishingMesh a) (hU : IsBounded U) (n : ℕ) : Finset PlaneSite :=
  (Germ.planeRecord hU (ha.1 n)).preimage planeEmbed planeEmbed_injective.injOn

theorem mem_regionSites (ha : IsVanishingMesh a) (hU : IsBounded U)
    (n : ℕ) (i : PlaneSite) :
    i ∈ regionSites ha hU n ↔ planarPoint (a n) i ∈ U := by
  rw [regionSites, Finset.mem_preimage, Germ.mem_planeRecord, lifted_planePoint]
  exact and_iff_right rfl

theorem RegularRecord.of_exact (hU : IsBounded U) (hΓ : CurveCover (frontier U))
    (hs : ∀ᶠ n in atTop, ∀ i : PlaneSite, i ∈ S n ↔ planarPoint (a n) i ∈ U) :
    RegularRecord a S :=
  ⟨U, frontier U, hU, hU.isCompact_closure.of_isClosed_subset
    isClosed_frontier frontier_subset_closure, hΓ, Subset.rfl,
    fun _ _ => hs.mono fun _ hn i _ => hn i⟩

theorem regular_regionSites (ha : IsVanishingMesh a) (hU : IsBounded U)
    (hΓ : CurveCover (frontier U)) : RegularRecord a (regionSites ha hU) :=
  RegularRecord.of_exact hU hΓ (.of_forall (mem_regionSites ha hU))

theorem RegularRecord.bounded (hs : RegularRecord a S) :
    ∃ U : Set ℂ, IsBounded U ∧ ∀ᶠ n in atTop, ∀ i ∈ S n, planarPoint (a n) i ∈ U := by
  obtain ⟨U, Γ, hu, hc, _, _, h⟩ := hs
  refine ⟨U ∪ thickening 1 Γ, hu.union hc.isBounded.thickening, ?_⟩
  filter_upwards [h 1 one_pos] with n hn
  intro i hi
  by_cases he : planarPoint (a n) i ∈ thickening 1 Γ
  · exact Or.inr he
  · exact Or.inl ((hn i he).mp hi)

end StripWindow.Likelihood

namespace Entropy.Planar.Patch

open StripWindow.Likelihood

variable (p : Patch) {a : ℕ → ℝ} (ha : IsVanishingMesh a) (V : ℕ → Finset PlaneSite)

def coreSites := regionSites ha p.bounded_core

def windowSites := regionSites ha p.bounded

def ringSites (n : ℕ) := p.windowSites ha n \ p.coreSites ha n

def outerSites (n : ℕ) := V n \ p.windowSites ha n

theorem mem_coreSites (n : ℕ) (i : PlaneSite) :
    i ∈ p.coreSites ha n ↔ planarPoint (a n) i ∈ p.core :=
  mem_regionSites ha p.bounded_core n i

theorem mem_windowSites (n : ℕ) (i : PlaneSite) :
    i ∈ p.windowSites ha n ↔ planarPoint (a n) i ∈ p.window :=
  mem_regionSites ha p.bounded n i

theorem mem_ringSites (n : ℕ) (i : PlaneSite) :
    i ∈ p.ringSites ha n ↔ planarPoint (a n) i ∈ p.ring := by
  rw [ringSites, Finset.mem_sdiff, mem_windowSites, mem_coreSites]
  rfl

theorem coreSites_subset (n : ℕ) : p.coreSites ha n ⊆ p.windowSites ha n :=
  fun i hi => (p.mem_windowSites ha n i).mpr (p.inside ((p.mem_coreSites ha n i).mp hi))

theorem core_regular : RegularRecord a (p.coreSites ha) :=
  regular_regionSites ha p.bounded_core p.core_cover

theorem window_regular : RegularRecord a (p.windowSites ha) :=
  regular_regionSites ha p.bounded p.window_cover

theorem ring_regular : RegularRecord a (p.ringSites ha) :=
  (p.window_regular ha).sdiff (p.core_regular ha)

theorem core_near :
    ∀ᶠ n in atTop, ∀ i ∈ p.coreSites ha n, planarPoint (a n) i ∈ closure p.core :=
  .of_forall fun n i hi => subset_closure ((p.mem_coreSites ha n i).mp hi)

/-- A single lower separation works for every finite truncation of the
exterior record, even if its volume is selected after the mesh. -/
theorem outer_far :
    ∃ l : ℝ, 0 < l ∧ ∀ n, ∀ i ∈ p.outerSites ha V n, ∀ z ∈ closure p.core,
      2 * l ≤ dist (latticePoint (a n) (planeEmbed i)) (Germ.lift z) := by
  obtain ⟨d, hd, h⟩ := p.compact_core.exists_thickening_subset_open p.open_window p.buffer
  refine ⟨d / 4, by linarith, ?_⟩
  intro n i hi z hz
  have he : d ≤ dist (planarPoint (a n) i) z := by
    by_contra! hn
    exact (Finset.mem_sdiff.mp hi).2 ((p.mem_windowSites ha n i).mpr
      (h (mem_thickening_iff.mpr ⟨z, hz, hn⟩)))
  have hh := Germ.dist_of_lift (planarPoint (a n) i) z
  rw [← lifted_planePoint, Germ.lift_planePoint (x := planeEmbed i) _ rfl, lifted_planePoint] at hh
  linarith only [hh, he]

theorem ratio_bound (ν : CriticalState) :
    ∃ C : ℝ, 1 ≤ C ∧
      Bounded (planeLaw ν) (p.coreSites ha) (p.outerSites ha V) C := by
  obtain ⟨l, hl, hf⟩ := p.outer_far ha V
  exact bounded_of_region ν p.bounded_core.closure ha.2 (.of_forall ha.1)
    hl (p.core_near ha) (.of_forall hf)

end Entropy.Planar.Patch
end UniqueCFT
end
