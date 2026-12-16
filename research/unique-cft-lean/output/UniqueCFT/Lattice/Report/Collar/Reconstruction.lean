module

public import UniqueCFT.Lattice.Report.Collar.Enlarge
public import UniqueCFT.Lattice.Report.Processing
import IsingI.Harnack.Cut
import Mathlib.Tactic.Linarith

/-! A pair of randomized shell observations can reconstruct the full
microscopic density. Only the two errors with a strict buffer and the
cost of the two thin collars enter the estimate. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open IsingI.Harnack (radius_triangle)
open Instrument (observedDensity)

variable {U V : Type*} [Fintype U] [Fintype V] {A B S T : Finset Site}

/-- L¹ error for the two-side projection onto the actual observed table. -/
def error (ν : CriticalState) (P : Instrument U) (Q : Instrument V) (S T : Finset Site) : ℝ :=
  ((microscopic ν S).pair (microscopic ν T)).mean
    (fun z => |Report.kernel ν S T z -
      (separate (P.given ν S) (Q.given ν T) z).mean (observedDensity ν P Q)|)

theorem error_le (ν : CriticalState) (P : Instrument U) (Q : Instrument V)
    (ha : A ⊆ S) (hb : B ⊆ T) (hp : P.sites ⊆ S) (hq : Q.sites ⊆ T) :
    error ν P Q S T ≤
      (P.spinDefect ν A T + Q.spinDefect ν S B) +
        2 * (loss ν.val (S \ A) A T + loss ν.val (T \ B) B S) := by
  have h := Instrument.shell_reconstruction_of_spins ν P Q hp S T
  have h₁ := spinDefect_enlarge ν P ha hp T
  have h₂ := spinDefect_enlarge ν Q hb hq S
  rw [Instrument.spinDefect_comm ν Q T S, Instrument.spinDefect_comm ν Q B S] at h₂
  exact h.trans (by linarith only [h₁, h₂])

lemma box_sub {r s : ℕ} (h : r ≤ s) : box r ⊆ box s :=
  fun _ hx => mem_box_iff_latticeRadius_le.mpr ((mem_box_iff_latticeRadius_le.mp hx).trans h)

lemma layer_outer {W : Finset Site} {s t : ℕ} (hw : box (s+t) ⊆ W) :
    (W \ box s) \ (W \ box (s+t)) = layer s t := by
  ext x
  have hp : x ∈ box (s+t) → x ∈ W := fun hx => hw hx
  simp only [layer, Finset.mem_sdiff]
  tauto

lemma apart_boxes {r s R : ℕ} (h : r + R ≤ s) (ha : A ⊆ box r)
    (hb : ∀ y ∈ B, y ∉ box s) : Apart A B R := by
  intro x hx y hy
  have hv := (mem_box_iff_latticeRadius_le.mp (ha hx))
  have ht := mt mem_box_iff_latticeRadius_le.mpr (hb y hy)
  have hh := radius_triangle y x 0
  simp only [sub_zero] at hh
  omega

lemma Apart.symm {R : ℕ} (h : Apart A B R) : Apart B A R := by
  intro y hy x hx
  rw [IsingI.Harnack.radius_symm]
  exact h x hx y hy

/-- The shape conditions are common to all instruments and alphabet sizes. -/
structure Shell (k N R r h s t : ℕ) (W : Finset Site) : Prop where
  width : 5 * R ≤ 2 * r
  bound : s + t ≤ k * R
  gap : r + h + 4 * R ≤ s
  inner : h * N ≤ R
  outer : t * N ≤ R
  room : box (s+t+4*R) ⊆ W

/-- At every sufficiently large scale and sufficiently small relative
thickness the remaining cost is at most ε, simultaneously for all
finite shell instruments on the critical state. -/
theorem exists_shell_bound (ν : CriticalState) (k : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ (b N : ℕ), 1 ≤ b ∧ 1 ≤ N ∧ ∀ (R r h s t : ℕ), b ≤ R →
      ∀ W : Finset Site, Shell k N R r h s t W →
      ∀ {U V : Type*} [Fintype U] [Fintype V] (P : Instrument U) (Q : Instrument V),
      P.sites ⊆ box (r+h) → Q.sites ⊆ W \ box s →
      error ν P Q (box (r+h)) (W \ box s) ≤
        P.spinDefect ν (box r) (W \ box s) +
          Q.spinDefect ν (box (r+h)) (W \ box (s+t)) + ε := by
  obtain ⟨b, N, hb, hn, hsmall⟩ := exists_cube_small ν k (show 0 < ε / 4 by linarith)
  refine ⟨b, N, hb, hn, ?_⟩
  intro R r h s t hr W hs U V _ _ P Q hp hq
  have hi := hs.width
  have hg := hs.gap
  have ht := hs.bound
  have h₁ : Apart (layer r h) (W \ box s) (4 * R) :=
    apart_boxes hg Finset.sdiff_subset (fun _ hx => (Finset.mem_sdiff.mp hx).2)
  have h₂ : Apart (layer s t) (box (r+h)) (4 * R) :=
    (apart_boxes hg (Finset.Subset.refl _) (fun _ hx => (Finset.mem_sdiff.mp hx).2)).symm
  have hI := (hsmall R r h hr hi hs.inner (by omega) _ h₁).1
  have hO := (hsmall R s t hr (by omega) hs.outer ht _ h₂).2 W hs.room
  have hA : box r ⊆ box (r+h) := box_sub (by omega)
  have hB : W \ box (s+t) ⊆ W \ box s := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hx).1, fun hm =>
      (Finset.mem_sdiff.mp hx).2 (box_sub (by omega : s ≤ s+t) hm)⟩
  refine (error_le ν P Q hA hB hp hq).trans ?_
  rw [layer_outer ((box_sub (by omega : s+t ≤ s+t+4*R)).trans hs.room)]
  change loss ν.val (box (r+h) \ box r) (box r) (W \ box s) < _ at hI
  exact add_le_add_right (by linarith only [hI, hO]) _

end UniqueCFT.Report.Collar
end
