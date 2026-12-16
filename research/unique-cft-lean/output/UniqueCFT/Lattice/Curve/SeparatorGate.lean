module

public import UniqueCFT.Lattice.Curve.SeparatorShield
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Indexing the disjoint terminal regions by natural numbers
puts the simultaneous cuts in the form used by the lattice bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Curve.Separator

open Set Filter Metric Geometry.Kelvin
open scoped Topology

variable {P B U V : Set ℂ} {r : ℝ}

variable {S : Separator P B U V} {i j : Fin S.count} {z : ℂ} {b : Bool}

def extend {m : ℕ} (F : Fin m → Set ℂ) (k : ℕ) := if h : k < m then F ⟨k,h⟩ else ∅

theorem collected {m : ℕ} (F : Fin m → Set ℂ) : collect (extend F) m = ⋃ i, F i := by
  ext w
  simp only [collect,mem_iUnion]
  constructor
  · rintro ⟨k,hk,h⟩
    exact ⟨⟨k,hk⟩,by simpa only [extend,dite_eq_left hk] using h⟩
  rintro ⟨⟨k,hk⟩,h⟩
  exact ⟨k,hk,by simpa only [extend,dite_eq_left hk] using h⟩

namespace Channel

variable (g : S.Channel r)

def gate (n : ℕ) : Gate where
  count := S.count
  base := extend (S.stone r)
  piece b := extend (S.pad r b)
  hole := g.hole
  wing := g.wing
  keep := g.keep
  guard := g.shield
  cut := g.cut
  seam := S.edge r
  δ := 1 / ((n:ℝ)+1)
  R := (n:ℝ)+1
  positive := by positivity
  radius := by positivity

theorem joint (n : ℕ) : (g.gate n).joint = S.allStones r := collected _

theorem ends (n : ℕ) (b : Bool) : (g.gate n).ends b = S.allPads r b := collected _

theorem restore (n : ℕ) (b : Bool) :
    (g.gate n).restore b = g.keep b ∪ g.shield b := rfl

theorem group (n : ℕ) (i : Fin S.count) :
    (g.gate n).group i.val = S.block r i := by
  simp only [Gate.group,gate,extend,dite_eq_left i.isLt,Fin.eta,block]

theorem before (n : ℕ) (i : Fin S.count) :
    (g.gate n).before i.val ⊆ ⋃ j : Fin S.count, ⋃ _ : j.val < i.val, closedBall (S.p j) (4*r) := by
  have hs {F : Fin S.count → Set ℂ} (hf : ∀ j, F j ⊆ S.block r j) :
      collect (extend F) i.val ⊆ ⋃ j : Fin S.count, ⋃ _ : j.val < i.val, closedBall (S.p j) (4*r) := by
    intro z hz
    obtain ⟨k,hk⟩ := mem_iUnion.mp hz
    obtain ⟨hki,hz'⟩ := mem_iUnion.mp hk
    have hj := hki.trans i.isLt
    rw [extend,dite_eq_left hj] at hz'
    exact mem_iUnion.mpr ⟨⟨k,hj⟩,mem_iUnion.mpr ⟨hki,
      mem_closedBall.mpr (block_bounds g.pos (hf _ hz')).le⟩⟩
  exact union_subset (union_subset (hs (F := S.pad r false)
    (fun _ => subset_union_left.trans subset_union_left))
    (hs (F := S.stone r) (fun _ => subset_union_right.trans subset_union_left)))
    (hs (F := S.pad r true) (fun _ => subset_union_right))

theorem block_gap (n : ℕ) (i : Fin S.count) :
    Disjoint (closure (S.block r i)) (closure ((g.gate n).before i.val)) := by
  have hs : S.block r i ⊆ closedBall (S.p i) (4*r) :=
    fun _ h => mem_closedBall.mpr (block_bounds g.pos h).le
  have hf := closure_minimal (g.before n i) (isClosed_iUnion_of_finite fun _ =>
    isClosed_iUnion_of_finite fun _ => isClosed_closedBall)
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hf hw)
  obtain ⟨hji,hj'⟩ := mem_iUnion.mp hj
  have hi := mem_closedBall.mp (closure_minimal hs isClosed_closedBall hz)
  have he : i = j := g.toScale.common (hi.trans (by linarith only [g.pos]))
    ((mem_closedBall.mp hj').trans (by linarith only [g.pos]))
  exact hji.ne (congrArg Fin.val he.symm)

end Channel

end UniqueCFT.Entropy.Sweep.Curve.Separator
end
