module

public import UniqueCFT.Lattice.Report.Collar.Wall
import Mathlib.Tactic.Linarith

/-! A single intermediate cube works for both replacement estimates.
All odds constants precede the choice of the two thin collars. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open ProbabilityTheory UniqueCFT.Transfer
open Entropy.Transfer (Averaging)
open Observation

open IsingI.Harnack (radius_triangle radius_symm)

variable {W : Finset Site} {s t : ℕ}

lemma exterior_sub (w : Finset Site) {s t : ℕ} (h : s ≤ t) :
    w \ box t ⊆ w \ box s :=
  fun _ hx => Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1,
    fun hi => (Finset.mem_sdiff.mp hx).2 (box_sub h hi)⟩

lemma outer_distance {i : Site} (hi : i ∈ W \ box s) :
    s < latticeRadius (i - 0) := by
  rw [sub_zero]
  exact lt_of_not_ge (fun h => (Finset.mem_sdiff.mp hi).2
    (mem_box_iff_latticeRadius_le.mpr h))

lemma inner_distance {i : Site} (hi : i ∈ box s) :
    latticeRadius (i - 0) ≤ s := by
  rw [sub_zero]
  exact mem_box_iff_latticeRadius_le.mp hi

theorem exists_wall (ν : CriticalState) (k : ℕ) :
    ∃ (b : ℕ) (C : ℝ), 1 ≤ b ∧ 1 ≤ C ∧
      ∀ {N R r h s t : ℕ} {W : Finset Site}, b ≤ R → Shell k N R r h s t W →
        Wall ν (box r) (W \ box (s+t)) (box (r+h)) (W \ box s)
          (shell 0 (r+h+2*R)) C := by
  obtain ⟨b, C, hb, hc, ho⟩ := exists_pair_odds ν (k+1) (by omega)
  refine ⟨b, C, hb, hc, ?_⟩
  intro N R r h s t W hR hw
  have hg := hw.gap
  have hk := hw.bound
  have hl : 1 ≤ R := hb.trans hR
  have hi : box r ⊆ box (r+h) := box_sub (by omega)
  have hu : W \ box (s+t) ⊆ W \ box s := exterior_sub _ (by omega)
  let H := shell 0 (r+h+2*R)
  have hh : BoundedAt H 0 (k+1) R := by
    intro i hm
    rw [mem_shell.mp hm, Nat.succ_mul k R]
    omega
  have ha : BoundedAt (box (r+h)) 0 (k+1) R := by
    intro i hm
    have := inner_distance hm
    rw [Nat.succ_mul]
    omega
  have he : Apart (box (r+h)) (W \ box s) R :=
    apart_boxes (by omega : r+h+R ≤ s) (Finset.Subset.refl _)
      (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  refine ⟨zero_lt_one.trans_le hc, hi, hu, separates_shell ν ?_ ?_, ho 0 R hR _ _ hh ?_,
    ho 0 R hR _ _ hh ?_, ho 0 R hR _ _ ha he, ho 0 R hR _ _ (fun _ hm => ha _ (hi hm))
      (fun _ hm => he _ (hi hm)), ho 0 R hR _ _ (fun _ hm => ha _ (hi hm))
      (fun _ hm _ hn => he _ (hi hm) _ (hu hn))⟩
  · intro i hm
    have := inner_distance hm
    omega
  · intro i hm
    have := outer_distance hm
    omega
  · intro i hm j hn
    have hd := radius_triangle j i 0
    rw [mem_shell.mp hm] at hd
    have := outer_distance hn
    omega
  intro i hm j hn
  have hd := radius_triangle i j 0
  rw [mem_shell.mp hm, radius_symm i j] at hd
  have := inner_distance hn
  omega

theorem exists_wall_loss (ν : CriticalState) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (b N : ℕ), 1 ≤ b ∧ 1 ≤ N ∧
      ∀ {R r h s t : ℕ} {W : Finset Site}, b ≤ R → Shell k N R r h s t W →
        loss ν.val (box (r+h) \ box r) (box r) (W \ box s) +
          loss ν.val ((W \ box s) \ (W \ box (s+t))) (W \ box (s+t)) (box r) ≤ ε := by
  obtain ⟨b, N, hb, hn, hl⟩ := exists_cube_small ν k (half_pos he)
  refine ⟨b, N, hb, hn, ?_⟩
  intro R r h s t W hr hs
  have hi := hs.width
  have hg := hs.gap
  have ht := hs.bound
  have h₁ : Apart (layer r h) (W \ box s) (4 * R) :=
    apart_boxes hg Finset.sdiff_subset (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  have h₂ : Apart (layer s t) (box r) (4 * R) :=
    (apart_boxes hg (box_sub (by omega : r ≤ r+h))
      (fun _ hx => (Finset.mem_sdiff.mp hx).2)).symm
  have hI := (hl R r h hr hi hs.inner (by omega) _ h₁).1
  have hO := (hl R s t hr (by omega) hs.outer ht _ h₂).2 W hs.room
  rw [layer_outer ((box_sub (by omega : s+t ≤ s+t+4*R)).trans hs.room)]
  exact (add_le_add hI.le hO.le).trans_eq (add_halves _)

end UniqueCFT.Report.Collar
end
