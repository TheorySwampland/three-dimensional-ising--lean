module

public import UniqueCFT.Geometry.Sector.Transfer.Panel
import Mathlib.Tactic.Linarith

/-! Two successive sector identities replace the left and right tails
by a constant, without changing the effect of the inner perturbation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer

open Wedge Set

def EitherCorners (c t z : ℝ) (A B C D : Profile) : Prop :=
  Corners c t z A B C D ∨ Corners c t z A C B D

theorem either_of_sign {s c t z : ℝ} {A B C D : Profile}
    (hs : s = 1 ∨ s = -1) (ha : Fits c t z A) (hb : Fits c t z B)
    (hc : Fits c t z C) (hd : Fits c t z D)
    (hl : ∀ y, s*(y-z) ≤ 0 → A y = C y ∧ B y = D y)
    (hr : ∀ y, 0 ≤ s*(y-z) → A y = B y ∧ C y = D y) : EitherCorners c t z A B C D := by
  rcases hs with rfl|rfl
  · exact Or.inl ⟨ha,hb,hc,hd,fun y h => (hl y (by linarith)).1,
      fun y h => (hl y (by linarith)).2,fun y h => (hr y (by linarith)).1,
      fun y h => (hr y (by linarith)).2⟩
  · exact Or.inr ⟨ha,hc,hb,hd,fun y h => (hr y (by linarith)).1,
      fun y h => (hr y (by linarith)).2,fun y h => (hl y (by linarith)).1,
      fun y h => (hl y (by linarith)).2⟩

namespace Panel
variable (p : Panel)

theorem change_le (F : Profile) : F - p.change ≤ F :=
  fun y => sub_le_self _ (p.change_nonneg y)

theorem lower_change {F : Profile} (h : p.tent ≤ F) (y : ℝ) :
    p.c ≤ (F - p.change) y :=
  le_sub_iff_add_le.mpr ((p.tent_lower y).trans (h y))

theorem lower {F : Profile} (h : p.tent ≤ F) (y : ℝ) : p.c ≤ F y :=
  (p.lower_change h y).trans (p.change_le F y)

theorem first :
    EitherCorners p.c p.t p.z (p.half - p.change) (p.pair - p.change) p.half p.pair := by
  have hh := p.half_le_pair.trans p.pair_le_Q
  apply either_of_sign p.hs
    ⟨p.cont_half.sub p.cont_change,p.lower_change p.tent_le_half,(p.change_le _).trans hh⟩
    ⟨p.cont_pair.sub p.cont_change,p.lower_change p.tent_le_pair,
      (p.change_le _).trans p.pair_le_Q⟩
    ⟨p.cont_half,p.lower p.tent_le_half,hh⟩
    ⟨p.cont_pair,p.lower p.tent_le_pair,p.pair_le_Q⟩
  · intro y hy
    simp only [Pi.sub_apply,p.change_left hy,sub_zero,and_self]
  · intro y hy
    simp only [Pi.sub_apply,p.half_eq hy,and_self]

theorem second :
    EitherCorners p.c p.t p.center (p.tent - p.change) (p.half - p.change) p.tent p.half := by
  have hh := p.half_le_pair.trans p.pair_le_R
  have ht := p.tent_le_half.trans hh
  have he (y) : -p.s * (y-p.center) = 2*p.m-p.u y := by
    rcases p.hs with h|h <;> rw [u,center,h] <;> ring
  apply either_of_sign (show -p.s = 1 ∨ -p.s = -1 by rcases p.hs with h|h <;> simp [h])
    ⟨p.cont_tent.sub p.cont_change,p.lower_change le_rfl,(p.change_le _).trans ht⟩
    ⟨p.cont_half.sub p.cont_change,p.lower_change p.tent_le_half,(p.change_le _).trans hh⟩
    ⟨p.cont_tent,p.lower le_rfl,ht⟩ ⟨p.cont_half,p.lower p.tent_le_half,hh⟩
  · intro y hy
    rw [he] at hy
    have h := p.change_right (y := y) (by linarith only [p.hm,hy])
    simp only [Pi.sub_apply,h,sub_zero,and_self]
  · intro y hy
    rw [he] at hy
    simp only [Pi.sub_apply,p.tent_eq (sub_nonneg.mp hy),and_self]

theorem bounded_tent : p.tent ∈ Level.bounded :=
  ⟨p.cont_tent,p.c,_,p.hc,fun y => ⟨p.lower le_rfl y,p.tent_upper y⟩⟩

theorem bounded_tent_change : p.tent - p.change ∈ Level.bounded :=
  ⟨p.cont_tent.sub p.cont_change,p.c,_,p.hc,
    fun y => ⟨p.lower_change le_rfl y,(p.change_le _ y).trans (p.tent_upper y)⟩⟩

end Panel
end UniqueCFT.Geometry.Sector.Transfer
end
