module

public import UniqueCFT.Lattice.Report.Speed.Record
import Mathlib.Tactic.Linarith

/-! Quantitative continuity of one true coarse step at a common output
slot. The comparison has two freely chosen buffers. One controls the
tail of the output specification and the other separates the fine
letter table from a distant fixed record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory Filter QFTModel.Ising3D Real
open Instrument (conditioned likelihood_integral_pos)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t d n m l r : ℕ} {W : Allowed P s} {U : Allowed P t}
    {Y : Allowed P (s*n)} {Z : Allowed P (t*n)}
    {a b : P.menu.A} {δ ε : ℝ} {i : P.menu.I} {hn : 0 < n}

def surround (j : ℕ) : Finset Site := insert 0 ((around 0 j).erase 0)

namespace Allowed

def finiteQ (W : Allowed P s) (j : ℕ) (c : P.menu.A) (x : Site → P.menu.A) : ℝ :=
  W.logRecord (surround j) (Function.update x 0 (x 0)) -
    W.logRecord (surround j) (Function.update x 0 c)

theorem finiteQ_eq (W : Allowed P s) (j : ℕ) (c : P.menu.A) (x : Site → P.menu.A) :
    W.finiteQ j c x =
      (conditioned W.copies ν.val ((around 0 j).erase 0) x (W.copies 0)).logRatio c (x 0) := by
  let _ : MeasurableSpace P.menu.A := ⊤
  let S := (around 0 j).erase 0
  have hi : 0 ∉ S := Finset.notMem_erase _ _
  have hh (u : P.menu.A) :
      log ((conditioned W.copies ν.val S x (W.copies 0)).mass u) =
        W.logRecord (surround j) (Function.update x 0 u) - W.logRecord S x := by
    rw [Instrument.conditioned_eq_ratio _ _ _ _ hi u, ← record_insert hi,
      Instrument.table_record, Instrument.table_record, log_div
        (likelihood_integral_pos _ _ _ _).ne' (likelihood_integral_pos _ _ _ _).ne']
    rfl
  rw [Law.logRatio_sub, hh, hh, sub_sub_sub_cancel_right]
  rfl

theorem finiteQ_error (W : Allowed P s) (j : ℕ) (c : P.menu.A) (x : Site → P.menu.A) :
    dist (W.finiteQ j c x) (W.q c x) ≤ 2 * (P.tail j / (P.menu.floor / 2)) := by
  rw [Real.dist_eq,finiteQ_eq,q]
  exact Law.logRatio_gap _ _ (half_pos P.menu.pos)
    (fun _ => Instrument.conditioned_lower _ _ _ _ _ fun _ => W.lower _ _)
    (W.conditional_lower _ _)
    (W.tail (n := j) (Finset.notMem_erase _ _) (Finset.Subset.refl _) (fun _ _ => rfl)) _ _

end Allowed

namespace Protocol.Certified

variable (C : P.Certified d n)

theorem update_dist (hy : W.Follows Y hn (W.automatic d n b))
    (hz : U.Follows Z hn (U.automatic d n b)) (hY : Y.slot = i) (hZ : Z.slot = i)
    {j : ℕ} (hS : (surround j).biUnion (Seam.cell n) ⊆ Seam.cell m 0)
    (hs : Shield ν r ε) (he : ε ≤ 1/2) (hl : 0 < l) (hm : m ≤ l)
    (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (c : P.menu.A) (x : Site → P.menu.A) :
    dist (Y.q c x) (Z.q c x) ≤ 4 * (P.tail j / (P.menu.floor / 2)) +
      8*ε + 2 * C.recordCost i r l (surround j).card * δ := by
  have ht := C.log_record_dist hy hz hY hZ hS hs he hl hm h
  have hd := (dist_sub_sub_le _ _ _ _).trans
    (add_le_add (ht (Function.update x 0 (x 0))) (ht (Function.update x 0 c)))
  refine (dist_triangle4 _ (Y.finiteQ j c x) (Z.finiteQ j c x) _).trans ?_
  rw [dist_comm (Y.q c x)]
  exact (add_le_add (add_le_add (Y.finiteQ_error j c x) hd) (Z.finiteQ_error j c x)).trans_eq
    (by ring)

include C in
theorem update_uniform (i : P.menu.I) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {s t : ℕ} {W : Allowed P s} {U : Allowed P t}
      {Y : Allowed P (s*n)} {Z : Allowed P (t*n)} {hn : 0 < n} {a b : P.menu.A},
      W.Follows Y hn (W.automatic d n b) → U.Follows Z hn (U.automatic d n b) →
      Y.slot = i → Z.slot = i → (∀ x, dist (W.q a x) (U.q a x) ≤ δ) →
      ∀ c x, dist (Y.q c x) (Z.q c x) < ε := by
  have htail := P.tendsto_tail.div_const (P.menu.floor / 2)
  rw [zero_div] at htail
  obtain ⟨j,hj⟩ := (htail.eventually_lt_const (show (0:ℝ) < ε/12 by positivity)).exists
  obtain ⟨m,hm⟩ := central_covers ((surround j).biUnion (Seam.cell n))
  let η := min (1/2) (ε/24)
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  obtain ⟨r,_,hr⟩ := exists_shield ν hη
  let B := 2 * C.recordCost i r (m+1) (surround j).card
  have hb : 0 ≤ B := mul_nonneg (by norm_num) (C.recordCost_nonneg _ _ _ _)
  let δ := ε / 3 / (B+1)
  have hd : 0 < δ := div_pos (by positivity) (by positivity)
  have he : (B+1) * δ = ε / 3 := mul_div_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  intro s t W U Y Z hn a b hy hz hY hZ h c x
  apply (C.update_dist hy hz hY hZ hm hr (min_le_left _ _) (Nat.succ_pos m)
    (Nat.le_succ m) h c x).trans_lt
  change 4 * (P.tail j / (P.menu.floor / 2)) + 8 * η + B * δ < ε
  have hη' : η ≤ ε/24 := min_le_right _ _
  linarith only [hj,hη',he,hd]

include C in
theorem update_eq (hy : W.Follows Y hn (W.automatic d n b))
    (hz : U.Follows Z hn (U.automatic d n b)) (hi : Y.slot = Z.slot)
    (h : W.q a = U.q a) (c : P.menu.A) : Y.q c = Z.q c := by
  funext x
  by_contra hne
  obtain ⟨δ,hδ,hc⟩ := C.update_uniform Z.slot (dist_pos.mpr hne)
  exact (lt_irrefl _) (hc (a := a) hy hz hi rfl (fun _ => by rw [h,dist_self]; exact hδ.le) c x)

end Protocol.Certified
end UniqueCFT.Report
end
