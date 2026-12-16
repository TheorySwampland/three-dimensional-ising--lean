module

public import UniqueCFT.Lattice.Report.Collar.Chain
public import UniqueCFT.Lattice.Report.Grid
import IsingI.Harnack.Cut

/-! A window around a moving layer isolates the exact translation
identity from all changes at the opposite face. Outside this window
the pinned and observed sets may be arbitrary finite sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Grid
open IsingI.Harnack (radius_triangle radius_symm)
open scoped Classical

/-- Translating the known record by one step adds the specified layer
on the whole protected neighborhood. -/
def Advances (A S : Finset Site) (d : Site) (R : ℕ) : Prop :=
  ∀ x, ∀ s ∈ S, latticeRadius (x - s) ≤ 3 * R →
    (x - d ∈ A ↔ x ∈ A ∨ x ∈ S)

/-- A fixed aspect ratio and a fixed clearance from the measured set. -/
def BoundedAt (S : Finset Site) (o : Site) (k R : ℕ) : Prop :=
  ∀ s ∈ S, latticeRadius (s - o) ≤ k * R

def Apart (S B : Finset Site) (r : ℕ) : Prop :=
  ∀ s ∈ S, ∀ y ∈ B, r ≤ latticeRadius (y - s)

private def near (S : Finset Site) (R : ℕ) (x : Site) : Prop :=
  ∃ s ∈ S, latticeRadius (x - s) ≤ 2 * R

private def retained (A S : Finset Site) (d : Site) (R i : ℕ) : Finset Site :=
  (translate (i • d) A).filter (near S R)

variable {A S B : Finset Site} {d o : Site} {k i R N : ℕ}

private lemma moves (hi : i ≤ N) (hn : latticeRadius d * N ≤ R) (x : Site) :
    latticeRadius (x - (x - i • d)) ≤ R := by
  rw [sub_sub_cancel, radius_dilate]
  exact (Nat.mul_le_mul_left _ hi).trans hn

private lemma layer_near (hi : i ≤ N) (hn : latticeRadius d * N ≤ R)
    (x : Site) (hx : x ∈ translate (i • d) S) : near S R x :=
  ⟨x - i • d, mem_translate.mp hx, (moves hi hn x).trans (by omega)⟩

private lemma next_retained (h : Advances A S d R) (hi : i < N)
    (hn : latticeRadius d * N ≤ R) :
    retained A S d R (i+1) = retained A S d R i ∪ translate (i • d) S := by
  ext x
  by_cases hx : near S R x
  · obtain ⟨s, hs, hxs⟩ := hx
    have hy : latticeRadius (x - i • d - s) ≤ 3 * R := by
      refine (radius_triangle _ x _).trans ?_
      rw [radius_symm (x - i • d) x]
      have := moves hi.le hn x
      omega
    have hnx : near S R x := ⟨s, hs, hxs⟩
    simp only [retained, Finset.mem_filter, Finset.mem_union, mem_translate, hnx, and_true,
      succ_nsmul, sub_add_eq_sub_sub, h _ s hs hy]
  · have hs : x ∉ translate (i • d) S := fun ht => hx (layer_near hi.le hn x ht)
    simp only [retained, Finset.mem_filter, Finset.mem_union, hx, hs, and_false, or_false]

private lemma acquired (h : Advances A S d R) (hn : latticeRadius d * N ≤ R)
    (hi : i ≤ N) (x : Site) (hx : x ∈ retained A S d R i \ retained A S d R 0) :
    ∃ s ∈ S, latticeRadius (x - s) ≤ R := by
  induction i with
  | zero => simp at hx
  | succ i ih =>
    obtain ⟨hx, hx'⟩ := Finset.mem_sdiff.mp hx
    rw [next_retained h hi hn] at hx
    rcases Finset.mem_union.mp hx with hs | hs
    · exact ih (by omega) (Finset.mem_sdiff.mpr ⟨hs, hx'⟩)
    exact ⟨x - i • d, mem_translate.mp hs, moves (by omega : i ≤ N) hn x⟩

private def remote (A S B : Finset Site) (d : Site) (R N : ℕ) : Finset Site :=
  (Finset.range N).biUnion fun i =>
    (translate (i • d) A \ retained A S d R i) ∪ translate (i • d) B

private lemma remote_far (hp : 0 < R) (hn : latticeRadius d * N ≤ R)
    (hb : Apart S B (4 * R)) {y : Site} (hy : y ∈ remote A S B d R N) :
    ¬ near S R y := by
  obtain ⟨i, hi, hy⟩ := Finset.mem_biUnion.mp hy
  rcases Finset.mem_union.mp hy with hm | hm
  · obtain ⟨ha, hc⟩ := Finset.mem_sdiff.mp hm
    exact fun hn' => hc (Finset.mem_filter.mpr ⟨ha, hn'⟩)
  rintro ⟨s, hs, ht⟩
  have hh := hb s hs _ (mem_translate.mp hm)
  have hj := radius_triangle (y - i • d) y s
  rw [radius_symm (y - i • d) y] at hj
  have := moves (Finset.mem_range.mp hi).le hn y
  omega

/-- Quantitative collar estimate on the actual critical infinite state.
The number of translates is independent of the entropy of the cell. -/
theorem exists_advance_bound (ν : CriticalState) (k : ℕ) :
    ∃ (b : ℕ) (M : ℝ), 1 ≤ b ∧ 0 ≤ M ∧
      ∀ (o : Site) (R : ℕ), b ≤ R → ∀ (A S B : Finset Site) (d : Site) (N : ℕ),
      Advances A S d R → BoundedAt S o k R → Apart S B (4 * R) →
      latticeRadius d * N ≤ R →
        N * loss ν.val S A B ^ 2 ≤ M := by
  obtain ⟨b, K, hb, hK, h⟩ := exists_chain ν (k+1) (by omega)
  refine ⟨b, 4 * (K - 1), hb, mul_nonneg (by norm_num) (sub_nonneg.mpr hK), ?_⟩
  intro o R hr A S B d N ha hs ht hn
  let C := retained A S d R
  let U := remote A S B d R N
  refine h o R hr N C U ?_ ?_ ?_ _ (loss_nonneg _ _ _ _) ?_
  · intro i hi
    change retained A S d R i ⊆ retained A S d R (i+1)
    rw [next_retained ha hi hn]
    exact Finset.subset_union_left
  · intro i hi x hx
    obtain ⟨s, hmem, hxs⟩ := acquired ha hn hi x hx
    have hp := hs s hmem
    have htri := radius_triangle x s o
    rw [Nat.succ_mul]
    omega
  · intro i hi x hx y hy
    obtain ⟨s, hmem, hxs⟩ := acquired ha hn hi x hx
    have hnot : ¬ near S R y := remote_far (hb.trans hr) hn ht hy
    have hys : ¬ latticeRadius (y - s) ≤ 2 * R :=
      fun hle => hnot ⟨s, hmem, hle⟩
    have htri := radius_triangle y x s
    omega
  · intro i hi
    apply translated_step ν (i • d) (Finset.filter_subset _ _) _ _ (next_retained ha hi hn)
    · intro y hy
      by_cases hc : y ∈ C i
      · exact Finset.mem_union_left _ hc
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr hi, Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, hc⟩)⟩)
    · intro y hy
      exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_union_right _ hy⟩

end UniqueCFT.Report.Collar
end
