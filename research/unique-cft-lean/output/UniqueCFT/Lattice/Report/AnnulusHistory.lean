module

public import UniqueCFT.Lattice.Report.AnnulusCut
public import UniqueCFT.Lattice.Report.Forget
import Mathlib.Tactic.Linarith

/-! A full microscopic annulus is a separator on the lattice. The cost
of changing an arbitrary exterior history is uniform in the inner and
observation radii, at the prescribed outer clearance. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Annulus

open Filter QFTModel.Ising3D Mixing
open Entropy (Pattern readPattern)
open Entropy.Transfer (pair Separates)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open scoped Classical Topology

variable {a r R u v T U V : ℝ}

theorem eventually_radius_lt (hr : 0 < r) (hR : r < R) :
    ∀ᶠ a in 𝓝[>] (0 : ℝ), radius r a < radius R a := by
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (sub_pos.mpr hR))] with a ha he
  change 0 < a at ha
  change a < R - r at he
  apply (Nat.cast_lt (α := ℝ)).mp
  apply (mul_lt_mul_iff_right₀ ha).mp
  linarith only [he, (scaled_radius ha hr).2, (scaled_radius ha (hr.trans hR)).1]

theorem zone_separates (ν : CriticalState) (ha : 0 < a) (hu : u ≤ T) (hv : v ≤ T)
    (hTU : radius T a < radius U a) (hV : U ≤ V)
    {B : Finset Site} (hb : Disjoint B (core V a)) :
    Separates ν.val (core u a) (zone v U a) B := by
  have hs : Transfer.shell 0 (radius U a) ⊆ zone v U a := by
    intro i hi
    have he := Transfer.mem_shell.mp hi
    rw [sub_zero] at he
    exact Finset.mem_sdiff.mpr ⟨mem_core.mpr he.le, fun h =>
      hTU.not_ge (he ▸ mem_core.mp (core_mono ha hv h))⟩
  have hd : Transfer.Boundary {i | latticeRadius (i-0) < radius U a} (zone v U a) := by
    intro n i hi j hj
    exact ((Transfer.shell_boundary 0 (radius U a)) n i hi j hj).imp
      (@hs _) (Or.imp (@hs _) id)
  refine hd.separates ν ?_ ?_
  · intro i hi
    change latticeRadius (i-0) < _
    rw [sub_zero]
    exact (mem_core.mp (core_mono ha hu hi)).trans_lt hTU
  · intro i hi
    change ¬ latticeRadius (i-0) < _
    rw [sub_zero]
    exact fun he => Finset.disjoint_left.mp hb hi (core_mono ha hV (mem_core.mpr he.le))

theorem exists_history_bound (ν : CriticalState) (ht : 0 < T) (hu : T < U) (hv : U < V) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      ∀ u v, u ≤ T → v ≤ T → ∀ B, Disjoint B (core V a) →
        Separates ν.val (core u a) (zone v U a) B ∧
          CrossRatioBound (pair ν.val (zone v U a) B) C := by
  obtain ⟨C, hc, h⟩ := exists_cut ν (ht.trans hu) hv
  refine ⟨C, hc, ?_⟩
  filter_upwards [self_mem_nhdsWithin, h, eventually_radius_lt ht hu]
    with a ha hcut hT u v hu' hv' B hb
  obtain ⟨_, _, hsep⟩ := hcut
  refine ⟨zone_separates ν ha hu' hv' hT hv.le hb, ?_⟩
  exact (hsep _ B (show zone v U a ⊆ core U a from Finset.sdiff_subset)
    (fun _ hi => le_of_not_ge fun h₁ => Finset.disjoint_left.mp hb hi (mem_core.mpr h₁))).2.2.2

end UniqueCFT.Report.Annulus
end
