module

public import UniqueCFT.Entropy.Inner.Rectangle.Layout
import Mathlib.Tactic.Linarith

/-! The two full disks survive the stepped opening. The residual
condition, outside the disks, has no points on the vertical axis. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle

open Set

variable {s : ℝ} {i j : Bool} {z : ℂ}

theorem row_iff : |(z - center s j).im| < 10*s ↔
    980*s < axis j z.im ∧ axis j z.im < 1000*s := by
  cases j <;> simp only [center,axis,Bool.false_eq_true,↓reduceIte,Complex.sub_im,abs_lt] <;>
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith

theorem mem_lifted {a b : ℝ} : z ∈ lifted s j a b ↔
    (980*s < axis j z.im ∧ axis j z.im < 1000*s) ∧
    a - chord (10*s) (z - center s j).im < z.re ∧
    z.re < b + chord (10*s) (z - center s j).im := by
  change z - center s j ∈ tube (10*s) a b ↔ _
  rw [mem_tube,row_iff,Complex.sub_re,show (center s j).re = 0 from rfl,sub_zero]

theorem disk_bounds (h : z ∈ disk s j) :
    |z.re| < 10*s ∧ 980*s < axis j z.im ∧ axis j z.im < 1000*s := by
  obtain ⟨hy,h₁,h₂⟩ := mem_lifted.mp h
  have hc := chord_le (row_iff.mpr hy)
  exact ⟨abs_lt.mpr ⟨by linarith,by linarith⟩,hy⟩

theorem joint_bounds (hs : 0 < s) (h : z ∈ joint s) :
    |z.re| < 10*s ∧ 980*s < |z.im| ∧ |z.im| < 1000*s := by
  have hh (k : Bool) (hk : z ∈ disk s k) :
      |z.re| < 10*s ∧ 980*s < |z.im| ∧ |z.im| < 1000*s := by
    obtain ⟨hx,hy,hy'⟩ := disk_bounds hk
    have hp : 0 < axis k z.im := by linarith only [hy,hs]
    rw [axis_pos hp] at hy hy'
    exact ⟨hx,hy,hy'⟩
  exact h.elim (hh true) (hh false)

theorem joint_residual (hs : 0 < s) : joint s ⊆ middle s \ hole s := by
  intro z hz
  obtain ⟨hx,hy,hy'⟩ := joint_bounds hs hz
  exact ⟨mem_middle.mpr ⟨hy',by linarith⟩,fun hh => hy.not_ge (hh.2.2 hx.le)⟩

theorem center_disk (hr : z.re = 0) (hy : 980*s < axis j z.im)
    (hy' : axis j z.im < 1000*s) : z ∈ disk s j := by
  have h := chord_pos (row_iff.mpr ⟨hy,hy'⟩)
  exact mem_lifted.mpr ⟨⟨hy,hy'⟩,by linarith,by linarith⟩

theorem center_joint (hs : 0 < s) (ho : z ∈ outer s) (hh : z ∉ hole s) (hr : z.re = 0) :
    z ∈ joint s := by
  have hy : 980*s < |z.im| := by
    by_contra! he
    exact hh ⟨by rw [hr,abs_zero]; linarith,by linarith,fun _ => he⟩
  rcases axis_choice z.im with h|h
  · exact Or.inl (center_disk hr (h.trans_gt hy) (h.trans_lt ho.2))
  · exact Or.inr (center_disk hr (h.trans_gt hy) (h.trans_lt ho.2))

theorem residual_cover (hs : 0 < s) :
    middle s \ hole s ⊆ wing s false ∪ wing s true ∪ joint s := by
  rintro z ⟨hm,hh⟩
  have ho := middle_outer hs hm
  by_cases hj : z ∈ joint s
  · exact Or.inr hj
  have hn : z.re ≠ 0 := fun h => hj (center_joint hs ho hh h)
  rcases hn.lt_or_gt with h|h
  · exact Or.inl (Or.inl ⟨ho,hh,hj,neg_pos.mpr h⟩)
  · exact Or.inl (Or.inr ⟨ho,hh,hj,h⟩)

theorem inlet (hs : 0 < s) (i : Bool) : panel s i \ middle s ⊆ wing s i := by
  rintro z h
  exact ⟨panel_outer hs i h.1,fun hh => h.2 (hole_middle hs hh),
    fun hj => h.2 (joint_residual hs hj).1, (by linarith only [hs,panel_side h])⟩

end UniqueCFT.Entropy.Sweep.Inner.Polygon.Rectangle
end
