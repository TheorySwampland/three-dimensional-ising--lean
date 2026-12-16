module

public import UniqueCFT.Geometry.Pulse.Short.Gate
import Mathlib.Tactic.Linarith

/-! A two-interval cover for the part of an edge selected at a given
scale. The coarse cover also applies to words with unboundedly many
changes of direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Short

open Set

variable {a L ε m : ℝ} {g : ℝ → ℝ} {i : Rails a L}

def Narrow (e : Track a L ε m g) (f : ℝ → ℝ) (U : ℝ) : Prop :=
  ∀ D : ℝ, 0 < D → ∃ x y : ℝ, ∀ p : ℝ, 0 ≤ p → p ≤ L → f p ≤ 4*D →
    e.coord p ∈ Icc x (x+(U+32*D)) ∪ Icc y (y+(U+32*D))

def Tracks.Slim (t : Tracks i ε m) (U : ℝ) : Prop :=
  ∃ f : ℝ → ℝ, UnitSlope f ∧ Narrow t.top f U ∧ Narrow t.bottom (-f) U

theorem Narrow.full (e : Track a L ε m g) (f : ℝ → ℝ) : Narrow e f L := by
  intro D hd
  refine ⟨0,0,fun p hp hq _ => Or.inl ⟨e.start.symm.trans_le (e.coord.monotone hp),?_⟩⟩
  exact ((e.coord.monotone hq).trans_eq e.finish).trans (by linarith only [hd])

theorem Tracks.coarse (t : Tracks i ε m) : t.Slim L :=
  ⟨0,fun x y => by simp,Narrow.full _ _,Narrow.full _ _⟩

end UniqueCFT.Geometry.Pulse.Short
end
