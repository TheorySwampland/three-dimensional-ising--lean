module

public import UniqueCFT.Lattice.PlaneShellCut
public import UniqueCFT.Entropy.PlaneRestriction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Product domination from a shell covering estimate

The same covering lemma applies to both comparisons. The first compares
the upper shells with the plane endpoints. The second compares the two
screen supports. Their separation grows with height, including at the
cap of the outer screen.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneShell.Geometry

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open Record Entropy Entropy.Mutual
open scoped Classical

variable (G : Geometry) {n : ℕ} {k P Q : Finset PlaneSite} {C : ℝ}

/-- The geometric covering estimate required by a specific level function. -/
def Cover (n : ℕ) (C : ℝ) : Prop :=
  ∀ S T : Finset ↥(box n), (∀ i ∈ S, 0 ≤ i.val 0) →
    (∀ i ∈ S, H i.val ≤ G.L + 13 * G.a ∧ |G.level i.val| ≤ 13 * G.a + H i.val) →
    (∀ i ∈ S, ∀ j ∈ T, G.a + H i.val ≤ 32 * (latticeRadius (j.val - i.val) : ℝ)) →
    BackgroundBound S T (Real.exp (C * (1 + G.L / G.a)))

theorem ends_level (hk : k ⊆ planeBox n) {j : ↥(box n)} (hj : j ∈ (G.layout hk).ends) :
    H j.val = 0 ∧ (G.level j.val ≤ G.a ∨ 15 * G.a ≤ G.level j.val) := by
  rcases Finset.mem_union.mp hj with h | h
  · obtain ⟨p, hp⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hp]
    exact ⟨H_plane p.val, Or.inl (G.core_mem p.prop)⟩
  · obtain ⟨p, hp⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hp]
    exact ⟨H_plane p.val, Or.inr (G.exterior_mem p.prop)⟩

theorem shell_size_le {i : ↥(box n)} (hi : i ∈ G.shells n) :
    H i.val ≤ G.L + 13 * G.a ∧ |G.level i.val| ≤ 13 * G.a + H i.val :=
  shell_size G.length_nonneg G.gap_large (abs_nonneg _) (G.lower i.val) (G.shells_mem hi)

theorem ends_bound (hc : G.Cover n C) (hk : k ⊆ planeBox n) :
    BackgroundBound (G.shells n) (G.layout hk).ends (Real.exp (C * (1 + G.L / G.a))) := by
  refine hc _ _ (fun i hi => (foldedBox_mem_side.mp (G.shells_upper n hi)).le)
    (fun _ hi => G.shell_size_le hi) ?_
  intro i hi j hj
  obtain ⟨hj₀, hj'⟩ := G.ends_level hk hj
  have hh := H_diff_le j.val i.val
  rw [hj₀, zero_sub, abs_neg, abs_of_nonneg (show 0 ≤ H i.val from abs_nonneg _)] at hh
  exact shell_far G.length_nonneg G.gap_large (abs_nonneg _) (G.lower i.val)
    (G.shells_mem hi) hj' hh (G.diff j.val i.val)

theorem near_support (hk : k ⊆ planeBox n) {i : ↥(box n)}
    (hi : i ∈ (G.nearScreen n k).support (G.layout hk)) :
    0 ≤ i.val 0 ∧ G.nearScore i.val ≤ 6 * G.a ∧
      H i.val ≤ G.L + 13 * G.a ∧ |G.level i.val| ≤ 13 * G.a + H i.val := by
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨p, hp⟩ := (mem_planeBlock_iff _ _).mp h
    have hs : p.val ∈ G.middle n k ∧ G.level (planeEmbed p.val) ≤ 6 * G.a :=
      Finset.mem_filter.mp p.prop
    have hl := (G.middle_mem hs.1).1
    rw [← hp, nearScore_plane, H_plane, abs_le]
    exact ⟨le_rfl, hs.2, by linarith [G.length_nonneg, G.gap_large],
      by linarith [G.gap_large], by linarith [hs.2, G.gap_large]⟩
  · have hm : i ∈ G.shells n := Finset.mem_union_left _ h
    have hb : G.nearBand i.val := (Finset.mem_filter.mp h).2
    exact ⟨(foldedBox_mem_side.mp (G.shells_upper n hm)).le,
      by linarith only [hb.2, G.gap_large], G.shell_size_le hm⟩

theorem far_support (hk : k ⊆ planeBox n) {j : ↥(box n)}
    (hj : j ∈ (G.farScreen n k).support (G.layout hk).swap) :
    10 * G.a ≤ G.farScore j.val := by
  rcases Finset.mem_union.mp hj with h | h
  · obtain ⟨p, hp⟩ := (mem_planeBlock_iff _ _).mp h
    rw [← hp, farScore_plane]
    exact (Finset.mem_filter.mp p.prop).2
  · have hb : G.farBand j.val := (Finset.mem_filter.mp h).2
    linarith only [hb.1, G.gap_large]

theorem screen_bound (hc : G.Cover n C) (hk : k ⊆ planeBox n) :
    BackgroundBound ((G.nearScreen n k).support (G.layout hk))
      ((G.farScreen n k).support (G.layout hk).swap) (Real.exp (C * (1 + G.L / G.a))) := by
  refine hc _ _ (fun _ hi => (G.near_support hk hi).1)
    (fun _ hi => (G.near_support hk hi).2.2) ?_
  intro i hi j hj
  exact screen_far G.length_nonneg G.gap_large (abs_nonneg _) (abs_nonneg _)
    (G.lower i.val) (G.near_support hk hi).2.1 (G.far_support hk hj)
    (H_diff_le j.val i.val) (G.diff j.val i.val)

/-- Product domination for arbitrary subsets of the two endpoints and
every prescribed pattern. The two shell costs add on the log scale. -/
theorem productBound (hc : G.Cover n C) (hz : k ⊆ planeBox n)
    (hp : P ⊆ planeBox n \ k) (hq : Q ⊆ planeBox n \ k) (hd : Disjoint P Q)
    (hP : ∀ i ∈ P, G.level (planeEmbed i) ≤ G.a)
    (hQ : ∀ i ∈ Q, 15 * G.a ≤ G.level (planeEmbed i)) (p : Pattern k) :
    ProductBound (finiteJoint (planePinnedLaw hz p) (planeBox n \ k) hd)
      (Real.exp (2 * C * (1 + G.L / G.a))) := by
  have h := (G.layout hz).productBound p (G.shells_upper n) (G.nearCut hz) (G.farCut hz)
    (G.ends_bound hc hz) (G.screen_bound hc hz)
  rw [← Real.exp_add, show C * (1 + G.L / G.a) + C * (1 + G.L / G.a) =
    2 * C * (1 + G.L / G.a) by ring] at h
  exact h.finiteJoint_mono (G.core_contains hp hP) (G.exterior_contains hq hQ)
    (Finset.union_subset (G.layout hz).left (G.layout hz).right)

end UniqueCFT.PlaneShell.Geometry
end
