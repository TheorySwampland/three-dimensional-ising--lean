module

public import UniqueCFT.Entropy.Inner.Far.Trim
public import UniqueCFT.Entropy.Inner.Far.Contact
public import UniqueCFT.Entropy.Inner.Far.Complement
import Mathlib.Tactic.Linarith

/-! At each of the four endpoints the retained two-arm comparison
is a physical disk experiment. Grouping the four experiments costs
three mutual informations, each paid with the same separated budget. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Partition Inner.Polygon.Rectangle

variable {ι : Type*} [DecidableEq ι] {T : Finset ι} {S : Finset ι → Finset ι → ℝ}
    {p : ι → ℂ} {g : Column} {r e : ℝ}

def pairReading (g : Column) (r : ℝ) (i : Bool) (T : Finset ι)
    (p : ι → ℂ) (S : Finset ι → ℝ) :=
  cmi S (clip T p (g.pair r true i)) (clip T p (g.disk r i true ∪ g.disk r i false))
    (clip T p (g.pair r false i))

namespace Valid
variable (h : g.Valid)
include h

theorem pair_bound (hr : r ∈ Icc g.N (2*g.N)) (hl : Law T S) (hc : g.Fees r T S p e)
    (i : Bool) :
    g.pairReading r i T p (S ∅) ≤
      g.reading r i true T p (S ∅) + g.reading r i false T p (S ∅) + e := by
  have hb := hc (h.vertical_fee hr i)
  simp only [group,clip_union] at hb
  simp only [pairReading,pair,clip_union,reading]
  exact hl.conditional_split_sharp _ _ _ _ _ _ hb

theorem fan_bound (hr : r ∈ Icc g.N (2*g.N)) (hl : Law T S) (hc : g.Fees r T S p e) :
    cmi (S ∅) (clip T p (g.fan r true)) (clip T p (g.J r)) (clip T p (g.fan r false)) ≤
      g.pairReading r false T p (S ∅) + g.pairReading r true T p (S ∅) + e := by
  have hb := hc (h.horizontal_fee hr)
  rw [← group_pair,← group_pair] at hb
  simp only [clip_union] at hb
  simp only [fan,J,clip_union,pairReading]
  exact hl.conditional_split_sharp _ _ _ _ _ _ hb

theorem finite_side (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve)
    (hl : Law T S) (hc : g.Fees r T S p e) :
    g.finiteSide r T p (S ∅) ≤ 16*e +
      (g.reading r false true T p (S ∅) + g.reading r false false T p (S ∅)) +
      (g.reading r true true T p (S ∅) + g.reading r true false T p (S ∅)) := by
  have hp : PureOn (S ∅) T := by simpa using hl.pure ∅ (Finset.empty_subset _)
  rw [h.finiteSide_eq hr.1 hp]
  linarith only [h.trimmed hr hφ hl hc,h.fan_bound hr hl hc,
    h.pair_bound hr hl hc false,h.pair_bound hr hl hc true]

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
