module

public import UniqueCFT.Lattice.Report.Speed.Rule
public import UniqueCFT.Lattice.Report.Speed.Shield
public import UniqueCFT.Lattice.Report.Speed.Calibration
public import UniqueCFT.Lattice.Report.FiniteConvergence

/-! The finite-record price of moving the fine specification. The
record pays for one change in the true input law, plus one change
of the automatic gain for each recorded letter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open MeasureTheory QFTModel.Ising3D Real
open Response.Block (Table entries)
open Instrument (likelihood)
open scoped Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s t d n m l r : ℕ} {W : Allowed P s} {U : Allowed P t}
    {Y : Allowed P (s*n)} {Z : Allowed P (t*n)}
    {a b : P.menu.A} {δ ε u v : ℝ} {i : P.menu.I} {hn : 0 < n}

namespace Allowed

def logRecord (W : Allowed P s) (S : Finset Site) (x : Site → P.menu.A) : ℝ :=
  log (∫ σ, likelihood W.copies S x σ ∂ν.val.toMeasure)

theorem Follows.log_record_dist (hy : W.Follows Y hn u) (hz : U.Follows Z hn v)
    (hY : Y.slot = i) (hZ : Z.slot = i)
    {S : Finset Site} (hS : S.biUnion (Seam.cell n) ⊆ Seam.cell m 0)
    (h : ∀ x : Table m P.menu.A, dist (log (((entries W.copies m).law ν.val).mass x))
      (log (((entries U.copies m).law ν.val).mass x)) ≤ δ)
    (x : Site → P.menu.A) :
    dist (Y.logRecord S x) (Z.logRecord S x) ≤
      δ + S.card * ((P.menu.rule i).gainCost * dist u v) := by
  let J := Seam.cell m 0
  let F := P.menu.rule i
  let T := F.update hn u P.menu.mark
  let V := F.update hn v P.menu.mark
  unfold Follows at hy hz
  rw [hY] at hy
  rw [hZ] at hz
  have ht : T.inputs S ⊆ J := by
    intro j hj
    have he : ∃ k ∈ S, j ∈ Seam.cell n k := by
      let _ : DecidableEq Site := fun x y => Classical.propDecidable (x = y)
      exact Finset.mem_biUnion.mp hj
    obtain ⟨k,hk,hj⟩ := he
    exact hS (Finset.mem_biUnion.mpr ⟨k,hk,hj⟩)
  have hv : V.inputs S ⊆ J := by
    intro j hj
    have he : ∃ k ∈ S, j ∈ Seam.cell n k := by
      let _ : DecidableEq Site := fun x y => Classical.propDecidable (x = y)
      exact Finset.mem_biUnion.mp hj
    obtain ⟨k,hk,hj⟩ := he
    exact hS (Finset.mem_biUnion.mpr ⟨k,hk,hj⟩)
  rw [logRecord,logRecord,hy.probability ν.val (x 0) x ht,hz.probability ν.val (x 0) x hv]
  exact Speed.log_dist_mean_pair (p := (entries W.copies m).law ν.val)
    (q := (entries U.copies m).law ν.val) h
    (f := (T.compile J (x 0)).probability S x) (g := (V.compile J (x 0)).probability S x)
    (fun _ => Finset.prod_pos (fun _ _ => Law.positive _ _))
    (fun _ => Finset.prod_pos (fun _ _ => Law.positive _ _))
    (fun y => F.log_record_gain_dist P.menu.pos hn (fun j => (P.menu.unit j).le)
      J S (x 0) x y u v)

end Allowed

namespace Protocol.Certified

variable (C : P.Certified d n)

def recordCost (i : P.menu.I) (r l k : ℕ) : ℝ :=
  2 * (Report.buffer r l).card + k *
    ((P.menu.rule i).gainCost * (C.high * n * (Report.buffer d n).card))

theorem recordCost_nonneg (i : P.menu.I) (r l k : ℕ) : 0 ≤ C.recordCost i r l k := by
  have := C.upper
  have := (P.menu.rule i).gainCost_nonneg P.menu.pos
  unfold recordCost
  positivity

theorem log_record_dist (hy : W.Follows Y hn (W.automatic d n b))
    (hz : U.Follows Z hn (U.automatic d n b)) (hY : Y.slot = i) (hZ : Z.slot = i)
    {S : Finset Site} (hS : S.biUnion (Seam.cell n) ⊆ Seam.cell m 0)
    (hs : Shield ν r ε) (he : ε ≤ 1/2) (hl : 0 < l) (hm : m ≤ l)
    (h : ∀ x, dist (W.q a x) (U.q a x) ≤ δ) (x : Site → P.menu.A) :
    dist (Y.logRecord S x) (Z.logRecord S x) ≤ 4*ε + C.recordCost i r l S.card * δ := by
  have ht := hy.log_record_dist hz hY hZ hS (Allowed.log_table_dist hs he hl hm h) x
  refine (ht.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (C.gain_dist h b)
      ((P.menu.rule i).gainCost_nonneg P.menu.pos)) (Nat.cast_nonneg S.card)))).trans_eq ?_
  unfold recordCost
  ring

end Protocol.Certified
end UniqueCFT.Report
end
