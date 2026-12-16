module

public import UniqueCFT.Lattice.PlaneShellLayout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Certified spin separators

At a crossing edge the vertex on the chosen side lies in the thicker
recorded band. A vertex at height zero is either already pinned or
belongs to the corresponding plane strip. At negative height its
reflection lies in the upper shell.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Record
open scoped Classical

variable {n : ℕ} {k U V M E : Finset PlaneSite} {Z A : Finset ↥(box n)}

private theorem plane_support (L : Layout n k U V M) (B : Screen M E Z A)
    {i : ↥(box n)} {p : PlaneSite} (hp : p ∈ E) (he : planeEmbed p = i.val) :
    i ∈ B.support L :=
  Finset.mem_union_left _ ((mem_planeBlock_iff _ _).mpr ⟨⟨p, hp⟩, he⟩)

private theorem band_covered (L : Layout n k U V M) (B : Screen M E Z A)
    (band : Site → Prop) (hflip : ∀ i, band (reflectSite 0 i) ↔ band i)
    (hstrip : ∀ p ∈ planeBox n \ k, band (planeEmbed p) → p ∈ E)
    (hshell : ∀ i ∈ upper n, band i.val → i ∈ A)
    (i : ↥(box n)) (hi : band i.val) :
    i ∈ planeBlock L.pins ∨ i ∈ B.support L ∨ (foldedBox n 0).flip i ∈ B.support L := by
  rcases lt_trichotomy (i.val 0) 0 with h | h | h
  · have hu : (foldedBox n 0).flip i ∈ upper n := by
      rw [upper, foldedBox_mem_side, foldedBox_flip_val, reflectSite_apply, Function.update_self]
      exact neg_pos.mpr h
    exact Or.inr (Or.inr (Finset.mem_union_right _
      (hshell _ hu ((hflip i.val).mpr hi))))
  · let p : PlaneSite := ![i.val 1, i.val 2]
    have he : planeEmbed p = i.val := by
      funext j
      fin_cases j
      · exact h.symm
      · rfl
      · rfl
    by_cases hk : p ∈ k
    · exact Or.inl ((mem_planeBlock_iff _ _).mpr ⟨⟨p, hk⟩, he⟩)
    have hp : p ∈ planeBox n := mem_planeBox.mpr (he.symm ▸ i.prop)
    exact Or.inr (Or.inl (plane_support L B
      (hstrip p (Finset.mem_sdiff.mpr ⟨hp, hk⟩) (he.symm ▸ hi)) he))
  · exact Or.inr (Or.inl (Finset.mem_union_right _
      (hshell _ (foldedBox_mem_side.mpr h) hi)))

namespace Geometry

variable (G : Geometry) (hk : k ⊆ planeBox n)

/-- The inner cut slopes toward the center. -/
def nearCut : ShellCut (G.layout hk) (G.nearScreen n k) where
  region := {i | G.nearScore i.val ≤ 4 * G.a}
  reflected i := by simp only [Set.mem_ofPred_eq, foldedBox_flip_val, nearScore_reflect]
  left i := by
    change G.nearScore (planeEmbed i.val) ≤ 4 * G.a
    rw [nearScore_plane]
    linarith only [G.gap_large, G.core_mem i.prop]
  right i := by
    change ¬ G.nearScore (planeEmbed i.val) ≤ 4 * G.a
    rw [nearScore_plane]
    linarith only [G.gap_large, G.exterior_mem i.prop]
  middle i hi := by
    change G.nearScore (planeEmbed i.val) ≤ 4 * G.a at hi
    rw [nearScore_plane] at hi
    have hs : i.val ∈ G.nearStrip n k :=
      Finset.mem_filter.mpr ⟨i.prop, by linarith only [G.gap_large, hi]⟩
    exact plane_support _ _ hs rfl
  top i hi hs := by
    change G.nearScore i.val ≤ 4 * G.a at hs
    rcases Finset.mem_union.mp hi with hy | ht
    · exact Finset.mem_union_right _ hy
    have h₁ := (Finset.mem_filter.mp ht).2.1
    exact False.elim (by linarith only [G.score_order i.val, G.gap_large, hs, h₁])
  crosses i hi j hj h := by
    have hcov := band_covered (G.layout hk) (G.nearScreen n k) G.nearBand
      (fun _ => by simp [nearBand]) (fun _ hp h => G.nearBand_strip hp h)
      (fun _ hu h => Finset.mem_filter.mpr ⟨hu, h⟩) i (G.near_crossing hi hj h)
    exact hcov.elim Or.inl fun h => Or.inr (h.imp_right Or.inl)

/-- The outer cut slopes away from the center and closes at a flat cap. -/
def farCut : ShellCut (G.layout hk).swap (G.farScreen n k) where
  region := {i | 12 * G.a ≤ G.farScore i.val}
  reflected i := by simp only [Set.mem_ofPred_eq, foldedBox_flip_val, farScore_reflect]
  left i := by
    change 12 * G.a ≤ G.farScore (planeEmbed i.val)
    rw [farScore_plane]
    linarith only [G.gap_large, G.exterior_mem i.prop]
  right i := by
    change ¬ 12 * G.a ≤ G.farScore (planeEmbed i.val)
    rw [farScore_plane]
    linarith only [G.gap_large, G.core_mem i.prop]
  middle i hi := by
    change 12 * G.a ≤ G.farScore (planeEmbed i.val) at hi
    rw [farScore_plane] at hi
    have hs : i.val ∈ G.farStrip n k :=
      Finset.mem_filter.mpr ⟨i.prop, by linarith only [G.gap_large, hi]⟩
    exact plane_support _ _ hs rfl
  top i hi hs := by
    change 12 * G.a ≤ G.farScore i.val at hs
    rcases Finset.mem_union.mp hi with hy | ht
    · have h₂ := (Finset.mem_filter.mp hy).2.2
      exact False.elim (by linarith only [G.score_order i.val, G.gap_large, hs, h₂])
    exact Finset.mem_union_right _ ht
  crosses i hi j hj h := by
    have hcov := band_covered (G.layout hk).swap (G.farScreen n k) G.farBand
      (fun _ => by simp [farBand]) (fun _ hp h => G.farBand_strip hp h)
      (fun _ hu h => Finset.mem_filter.mpr ⟨hu, h⟩) i (G.far_crossing hi hj h)
    exact hcov.elim Or.inl fun h => Or.inr (h.imp_right Or.inl)

end Geometry
end UniqueCFT.PlaneShell
end
