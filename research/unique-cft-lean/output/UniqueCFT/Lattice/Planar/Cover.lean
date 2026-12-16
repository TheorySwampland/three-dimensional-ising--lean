module

public import UniqueCFT.Lattice.Planar.Records
public import UniqueCFT.Lattice.Narrow.Separator
public import UniqueCFT.Entropy.Planar.Basis.Cofinal
import Mathlib.Tactic.Linarith

/-! Compact covering by admissible stages. No boundary regularity of
the surrounding open set is assumed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Set Metric Bornology Narrow QFTModel.Ising3D

variable {A K : Set ℂ}

private theorem cover_region (ho : IsOpen A) (hk : K ⊆ A) (hc : IsCompact K) :
    ∃ U : Set ℂ, K ⊆ U ∧ closure U ⊆ A ∧ IsOpen U ∧
      IsBounded U ∧ CurveCover (frontier U) := by
  obtain ⟨δ, hδ, ht⟩ := hc.exists_cthickening_subset_open ho hk
  have hs : ∀ x ∈ K, ∀ y ∈ (cthickening δ K)ᶜ, 4 * (δ / 4) ≤ dist x y := by
    intro x hx y hy
    by_contra! h
    exact hy (closedBall_subset_cthickening hx δ (mem_closedBall.mpr (by
      rw [dist_comm]
      linarith)))
  obtain ⟨u⟩ := exists_separator hc.isBounded (by positivity) hs
  have hu : u.region ⊆ cthickening δ K := by
    intro x hx
    by_contra hn
    exact u.outside hn hx
  exact ⟨u.region, u.inside, (closure_minimal hu isClosed_cthickening).trans ht,
    u.open_region, u.bounded, u.cover⟩

theorem Patch.covers_compact (ho : IsOpen A) (ha : A.Nonempty)
    (hk : K ⊆ A) (hc : IsCompact K) :
    ∃ i : Patch, closure i.window ⊆ A ∧ K ⊆ i.core := by
  obtain ⟨z, hz⟩ := ha
  obtain ⟨U, hu, hu', hou, hbu, hcu⟩ :=
    cover_region ho (insert_subset hz hk) (hc.insert z)
  obtain ⟨V, hv, hv', hov, hbv, hcv⟩ :=
    cover_region ho hu' hbu.isCompact_closure
  exact ⟨⟨U, V, ⟨z, hu (mem_insert _ _)⟩, hou, hov, hbv, hv, hcu, hcv⟩,
    hv', (subset_insert _ _).trans hu⟩

theorem Records.covers_compact {μ : FieldLaw} (D : Records μ)
    (ho : IsOpen A) (ha : A.Nonempty) : D.system.CoversCompact A :=
  fun _ hk hc => Patch.covers_compact ho ha hk hc

end UniqueCFT.Entropy.Planar
end
