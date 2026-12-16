module

public import UniqueCFT.Entropy.Inner.Far.Cut
public import UniqueCFT.Entropy.Inner.Far.BridgeActive
import Mathlib.Tactic.Linarith

/-! Separation tests based on the same four tips. The side of a
point near a tip is determined by its horizontal displacement. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric

variable {g : Column} {r : ℝ} {i j a : Bool} {z w : ℂ}

def fee (g : Column) (r : ℝ) (P Q : Set ℂ) :=
  Sweep.Column.Proximity P Q (g.tips r) (20*g.L) (g.ρ/10^7) (10^8)

theorem v_abs (g : Column) (r : ℝ) (i j : Bool) (z : ℂ) :
    |g.v r i j z| = |z.im - g.level r i j| := by
  cases j
  · rfl
  · exact abs_sub_comm _ _

theorem u_abs (g : Column) (i : Bool) (z : ℂ) : g.u i z = |z.re + g.anchor i| := by
  rw [u,← neg_add',abs_neg]

theorem other_side (g : Column) (a : Bool) : g.side (!a) = (g.side a)ᶜ := by
  cases a <;> simp [side]

namespace Valid

variable (h : g.Valid)
include h

theorem level_bound (hr : r ∈ Icc g.N (2*g.N)) (i j : Bool) :
    |g.level r i j| ≤ 3*g.N/4 := by
  have hh := h.height_bounds hr i
  cases j <;> rw [abs_le] <;> simp only [level,Bool.false_eq_true,↓reduceIte] <;>
    constructor <;> linarith only [h.scale,hr.1,hr.2,h.depth_le,h.depth_pos,hh.1,hh.2]

theorem near_level (hr : r ∈ Icc g.N (2*g.N)) (hv : |g.v r i j z| ≤ g.N/4) :
    |z.im| ≤ g.N := by
  rw [v_abs] at hv
  have hh := h.level_bound hr i j
  exact (abs_le.mpr ⟨by linarith only [(abs_le.mp hv).1,(abs_le.mp hh).1],
    by linarith only [(abs_le.mp hv).2,(abs_le.mp hh).2]⟩)

theorem close_level (hr : r ∈ Icc g.N (2*g.N)) (hz : g.close r i j z) :
    |z.im| ≤ g.N :=
  h.near_level hr (hz.2.trans (by linarith only [(h.rad_bounds j).2,h.scale]))

theorem side_test (hy : |z.im| ≤ 2*g.N) (hu : g.u i z ≤ g.N) :
    z ∈ g.middle ↔ if i then 0 < z.re + g.anchor i else z.re + g.anchor i < 0 := by
  rw [u_abs] at hu
  cases i
  · have hx : -z.re < g.L' := by
      change |z.re + -g.L| ≤ g.N at hu
      linarith only [(abs_le.mp hu).1,h.order_end,h.far_end,h.scale]
    simp only [middle,mem_ofPred_eq,mem_Ioo,hx,hy,and_true,anchor,
      Bool.false_eq_true,↓reduceIte]
    constructor <;> intro he <;> linarith only [he]
  · have hx : -g.L < -z.re := by
      change |z.re + g.L'| ≤ g.N at hu
      linarith only [(abs_le.mp hu).2,h.order_end,h.far_end,h.scale]
    simp only [middle,mem_ofPred_eq,mem_Ioo,hx,hy,true_and,and_true,anchor,↓reduceIte]
    constructor <;> intro he <;> linarith only [he]

theorem signed_side (hz : z ∈ g.side a) (hy : |z.im| ≤ 2*g.N)
    (hu : g.u i z ≤ g.N) :
    if a = i then 0 ≤ z.re + g.anchor i else z.re + g.anchor i ≤ 0 := by
  have he := h.side_test hy hu
  cases a <;> cases i <;> simp only [side,mem_compl_iff,Bool.false_eq_true,Bool.true_eq_false,
    ↓reduceIte] at hz he ⊢
  · exact not_lt.mp (mt he.mpr hz)
  · exact not_lt.mp (mt he.mpr hz)
  · exact (he.mp hz).le
  · exact (he.mp hz).le

theorem same_side (hz : z ∈ g.side a) (hy : |z.im| ≤ g.N)
    (hu : g.u i z ≤ g.N/2) (hd : dist z w < g.u i z) : w ∈ g.side a := by
  by_contra hm
  have hw : w ∈ g.side (!a) := by rw [other_side]; exact hm
  have hv : |w.im| ≤ 2*g.N := abs_le.mpr
    ⟨by linarith only [(abs_le.mp (im_dist z w)).2,(abs_le.mp hy).1,hd,hu,h.scale],
      by linarith only [(abs_le.mp (im_dist z w)).1,(abs_le.mp hy).2,hd,hu,h.scale]⟩
  have hw' : g.u i w ≤ g.N := by linarith only [(abs_le.mp (g.u_dist i z w)).1,hu,hd]
  have h₁ := h.signed_side hz (hy.trans (by linarith only [h.scale]))
    (hu.trans (by linarith only [h.scale]))
  have h₂ := h.signed_side hw hv hw'
  have ht := abs_le.mp (re_dist z w)
  rw [u_abs] at hd
  by_cases he : a = i
  · rw [ite_eq_left he] at h₁
    rw [ite_eq_right (by cases a <;> cases i <;> simp_all : (!a) ≠ i)] at h₂
    rw [abs_of_nonneg h₁] at hd
    linarith only [hd,h₂,ht.2]
  · rw [ite_eq_right he] at h₁
    rw [ite_eq_left (by cases a <;> cases i <;> simp_all : (!a) = i)] at h₂
    rw [abs_of_nonpos h₁] at hd
    linarith only [hd,h₂,ht.1]

theorem different_tip (hr : r ∈ Icc g.N (2*g.N)) {i' j' : Bool}
    (hu : g.u i z ≤ g.N/10) (hv : |g.v r i j z| ≤ g.N/10)
    (hu' : g.u i' z ≤ g.N/10) (hv' : |g.v r i' j' z| ≤ g.N/10) :
    i = i' ∧ j = j' := by
  have he : i = i' := by
    cases i <;> cases i' <;> first | rfl | linarith only [hu,hu',g.anchor_gap z,
      h.far_end,h.order_end,h.scale]
  subst i'
  refine ⟨rfl,?_⟩
  cases j <;> cases j' <;> first | rfl | linarith only [(abs_le.mp hv).2,
    (abs_le.mp hv').2,(h.v_total hr i z).1,h.scale]

theorem free_of_disk (hr : r ∈ Icc g.N (2*g.N))
    (hu : g.u i z ≤ g.N/10) (hv : |g.v r i j z| ≤ g.N/10)
    (ht : g.rad j ≤ g.u i z) : z ∉ g.J r := by
  have hd (i' j' : Bool) (hz : z ∈ g.disk r i' j') : False := by
    obtain ⟨hx,hy,hz⟩ := disk_bounds h hz
    have hh := (h.rad_bounds j').2
    obtain ⟨rfl,rfl⟩ := h.different_tip hr hu hv
      (show g.u i' z ≤ g.N/10 by linarith only [hh,hx,h.scale])
      (show |g.v r i' j' z| ≤ g.N/10 by
        rw [abs_of_pos hy]; linarith only [hh,hz,h.scale])
    exact hx.not_ge ht
  rintro ((h'|h')|h'|h') <;> exact hd _ _ h'

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
