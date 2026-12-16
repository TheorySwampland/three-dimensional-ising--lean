module

public import UniqueCFT.Geometry.Sector.Transfer.Flatten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Using the two reflected perturbations together. On an expanding
central interval the resulting profile agrees exactly with the constant
lower level, while the two outer tails have not moved. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Transfer.Panel

open Wedge

variable (p : Panel)

def other : Panel where
  c := p.c
  t := p.t
  z := p.z
  m := p.m
  s := -p.s
  hc := p.hc
  ht := p.ht
  hm := p.hm
  hs := by rcases p.hs with h|h <;> simp [h]

theorem u_other (y : ℝ) : p.other.u y = -p.u y := neg_mul _ _

def both : Profile := (p.Q - p.change) ⊓ (p.Q - p.other.change)

theorem both_upper : p.both ≤ p.Q := inf_le_of_left_le (p.change_le _)

theorem both_lower (y : ℝ) : p.c ≤ p.both y :=
  le_min (p.lower_change (p.tent_le_pair.trans p.pair_le_Q) y)
    (p.other.lower_change (p.other.tent_le_pair.trans p.other.pair_le_Q) y)

theorem both_corners :
    EitherCorners p.c p.t p.z p.both (p.Q - p.change) (p.Q - p.other.change) p.Q := by
  have h := p.tent_le_pair.trans p.pair_le_Q
  have hs := p.other.tent_le_pair.trans p.other.pair_le_Q
  have hc := p.cont_Q.sub p.cont_change
  have hc' := p.cont_Q.sub p.other.cont_change
  apply either_of_sign (A := p.both) (B := p.Q - p.change) (C := p.Q - p.other.change)
    (D := p.Q) p.hs
    ⟨hc.min hc',p.both_lower,p.both_upper⟩
    ⟨hc,p.lower_change h,p.change_le _⟩
    ⟨hc',p.other.lower_change hs,p.other.change_le _⟩ (Fits.roof p.ht p.c p.z)
  · intro y hy
    have he : (p.Q - p.change) y = p.Q y := by rw [Pi.sub_apply,p.change_left hy,sub_zero]
    exact ⟨by rw [both,Pi.inf_apply,he,min_eq_right (p.other.change_le _ y)],he⟩
  · intro y hy
    have hl : p.other.u y ≤ 0 := by rw [p.u_other]; exact neg_nonpos.mpr hy
    have he : (p.Q - p.other.change) y = p.Q y := by
      rw [Pi.sub_apply,p.other.change_left hl,sub_zero]
    exact ⟨by rw [both,Pi.inf_apply,he,min_eq_left (p.change_le _ y)],he⟩

theorem stays (y : ℝ) :
    max ((p.Q - p.change) y) ((p.Q - p.other.change) y) = p.Q y := by
  rcases le_total (p.u y) 0 with h|h
  · rw [Pi.sub_apply,p.change_left h,sub_zero,max_eq_left (p.other.change_le _ y)]
  · have hl : p.other.u y ≤ 0 := by rw [p.u_other]; exact neg_nonpos.mpr h
    rw [Pi.sub_apply p.Q p.other.change,p.other.change_left hl,sub_zero,
      max_eq_right (p.change_le _ y)]

theorem flat {y : ℝ} (h : 0 ≤ p.u y) (hu : p.u y ≤ p.m / 2) :
    (p.Q - p.change) y = p.c := by
  rw [Pi.sub_apply,p.Q_eq,change,min_eq_left (by linarith only [hu]),max_eq_right h]
  ring

theorem both_flat {y : ℝ} (h : |y-p.z| ≤ p.m / 2) : p.both y = p.c := by
  have hu : |p.u y| ≤ p.m/2 := by
    rw [u,abs_mul,show |p.s| = 1 by rcases p.hs with he|he <;> simp [he],one_mul]
    exact h
  apply le_antisymm _ (p.both_lower y)
  rcases le_total 0 (p.u y) with hp|hp
  · exact (min_le_left _ _).trans_eq (p.flat hp (abs_le.mp hu).2)
  · have h₁ : 0 ≤ p.other.u y := by rw [p.u_other]; exact neg_nonneg.mpr hp
    have h₂ : p.other.u y ≤ p.other.m/2 := by
      rw [p.u_other]
      exact neg_le.mpr (abs_le.mp hu).1
    exact (min_le_right _ _).trans_eq (p.other.flat h₁ h₂)

end UniqueCFT.Geometry.Sector.Transfer.Panel
end
