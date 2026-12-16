module

public import UniqueCFT.Lattice.Loop.ContactReverseBoundary

/-! At a concave crossing, keep only the part of each rectangular
wing lying between the two slightly enlarged arcs. The allowance is
zero at the join and linear in the transverse distance beyond it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Set Metric Curve Reverse

def tightPiece (m L ρ : ℝ) (o i : Bool) : Set ℂ :=
  innerPiece m L ρ o i ∩ {z | ∀ b, radius L ρ b ^ 2 <
    side m z ^ 2 + high m L ρ o b z ^ 2 + ρ * (orient i (side m z) - ρ/2)}

def tightWhole (m L ρ : ℝ) (o : Bool) : Set ℂ :=
  tightPiece m L ρ o false ∪ innerBase m L ρ o ∪ tightPiece m L ρ o true

theorem tight_sub (m L ρ : ℝ) (o i : Bool) :
    tightPiece m L ρ o i ⊆ innerPiece m L ρ o i := inter_subset_left

theorem tightWhole_sub (m L ρ : ℝ) (o : Bool) : tightWhole m L ρ o ⊆ whole m L ρ o :=
  union_subset_union (union_subset_union (tight_sub _ _ _ _ _) Subset.rfl) (tight_sub _ _ _ _ _)

theorem tightPiece_open (m L ρ : ℝ) (o i : Bool) : IsOpen (tightPiece m L ρ o i) := by
  have hx := ((lines_side m).sign i).cont
  have hy := ((lines_height m o).shift L).abs.cont
  refine ((isOpen_lt continuous_const hx).inter ((isOpen_lt hx continuous_const).inter
    (isOpen_lt hy continuous_const))).inter ?_
  rw [ofPred_forall]
  apply isOpen_iInter_of_finite
  intro b
  exact isOpen_lt continuous_const ((((lines_side m).cont.pow 2).add
    ((lines_high m L ρ o b).cont.pow 2)).add (continuous_const.mul (hx.sub continuous_const)))

theorem base_inner_open (m L ρ : ℝ) (o : Bool) : IsOpen (innerBase m L ρ o) := by
  have hx := (lines_side m).cont
  have hy := (lines_height m o).cont
  exact (isOpen_lt hx.abs continuous_const).inter
    ((isOpen_lt (hy.sub continuous_const).abs continuous_const).inter
      ((isOpen_lt continuous_const ((hx.pow 2).add (hy.pow 2))).inter
        (isOpen_lt continuous_const ((hx.pow 2).add ((hy.sub continuous_const).pow 2)))))

theorem tightPiece_bounded {m L ρ : ℝ} (hL : L ∈ Icc (1/8:ℝ) 12) (hρ : 0 < ρ)
    (hs : 200*ρ ≤ 1/32) (o i : Bool) : Bornology.IsBounded (tightPiece m L ρ o i) :=
  (innerPiece_bounded hL hρ hs o i).subset (tight_sub _ _ _ _ _)

end UniqueCFT.Entropy.Sweep.ArcLoop
end
