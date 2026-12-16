module

public import UniqueCFT.Lattice.Collar.Side
public import UniqueCFT.Lattice.Curve.State
public import UniqueCFT.Lattice.Curve.Flex
public import UniqueCFT.Lattice.Curve.OuterReading

/-! Open representatives of the finitely many states of a radial
cut. The retained and omitted portions use the same pair of levels
on both sides of the folded axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Set Metric Bornology Entropy.Sweep.Curve

def accepts (c : LineCut.Portion) (a b x : ℝ) : Prop :=
  match c with
  | .empty => False
  | .near => x < a
  | .far => b < x
  | .rest => x < a ∨ b < x
  | .wing => True
  | .joined => True

def pieceArea (r t u ρ a b : ℝ) (E : Set ℂ) (c : LineCut.Portion) (i : Bool) :=
  (E \ closedBall (0:ℂ) (r-ρ)) ∩
    {z | 0 < orient i (across t u z) ∧ accepts c a b (orient i (across t u z))}

def stateArea (r t u ρ a b : ℝ) (E : Set ℂ) (s : LineCut.State) :=
  (if s.joint then pair r t u ρ else ∅) ∪
    pieceArea r t u ρ a b E s.left false ∪ pieceArea r t u ρ a b E s.right true

variable {E : Set ℂ}

theorem accepts_open (c : LineCut.Portion) (a b : ℝ) {f : ℂ → ℝ} (hf : Continuous f) :
    IsOpen {z | accepts c a b (f z)} := by
  cases c
  · exact isOpen_empty
  · exact isOpen_lt hf continuous_const
  · exact isOpen_lt continuous_const hf
  · exact (isOpen_lt hf continuous_const).union (isOpen_lt continuous_const hf)
  · exact isOpen_univ
  · exact isOpen_univ

theorem pieceArea_open (r t u ρ a b : ℝ) (ho : IsOpen E) (c : LineCut.Portion) (i : Bool) :
    IsOpen (pieceArea r t u ρ a b E c i) :=
  (ho.sdiff isClosed_closedBall).inter ((isOpen_lt continuous_const (cont_across t u i)).inter
    (accepts_open c a b (cont_across t u i)))

theorem stateArea_open (r t u ρ a b : ℝ) (ho : IsOpen E) (s : LineCut.State) :
    IsOpen (stateArea r t u ρ a b E s) := by
  have hh : IsOpen (if s.joint then pair r t u ρ else ∅) := by
    split
    · exact pair_open _ _ _ _
    · exact isOpen_empty
  exact (hh.union (pieceArea_open _ _ _ _ _ _ ho _ _)).union (pieceArea_open _ _ _ _ _ _ ho _ _)

theorem pieceArea_bound (r t u ρ a b : ℝ) (he : IsBounded E) (c : LineCut.Portion) (i : Bool) :
    IsBounded (pieceArea r t u ρ a b E c i) := he.subset (inter_subset_left.trans sdiff_subset)

theorem stateArea_bound (r t u ρ a b : ℝ) (he : IsBounded E) (s : LineCut.State) :
    IsBounded (stateArea r t u ρ a b E s) := by
  have hh : IsBounded (if s.joint then pair r t u ρ else ∅) := by
    split
    · exact isBounded_ball.union isBounded_ball
    · exact isBounded_empty
  exact (hh.union (pieceArea_bound _ _ _ _ _ _ he _ _)).union (pieceArea_bound _ _ _ _ _ _ he _ _)

end UniqueCFT.Geometry.Collar.Band
end
