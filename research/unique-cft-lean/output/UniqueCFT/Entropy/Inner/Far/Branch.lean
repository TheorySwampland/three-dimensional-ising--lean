module

public import UniqueCFT.Entropy.Inner.Far.Guard
public import UniqueCFT.Entropy.TubeRegion
import Mathlib.Tactic.Linarith

/-! Enlarge each surviving wing, together with its restored guard,
to the corresponding disk swept by twice its radius. No reflection
of the lattice is used at the lower endpoints. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far.Column

open Set Metric

variable (g : Column)

def sweep (r : ℝ) (i j : Bool) (a b : ℝ) :=
  {z | z - g.center r i j ∈ tube (g.rad j) a b}

def negative (r : ℝ) (i j : Bool) :=
  g.sweep r i j (-(2*g.rad j)) 0 \ g.disk r i j

def positive (r : ℝ) (i j : Bool) :=
  g.sweep r i j 0 (2*g.rad j) \ g.disk r i j

def branch (r : ℝ) (a i j : Bool) :=
  if a = i then g.positive r i j else g.negative r i j

def pair (r : ℝ) (a i : Bool) := g.branch r a i true ∪ g.branch r a i false

def fan (r : ℝ) (a : Bool) := g.pair r a false ∪ g.pair r a true

def group (r : ℝ) (i j : Bool) :=
  g.branch r true i j ∪ g.disk r i j ∪ g.branch r false i j

theorem branch_fan (r : ℝ) (a i j : Bool) : g.branch r a i j ⊆ g.fan r a := by
  have h₁ : g.branch r a i j ⊆ g.pair r a i :=
    by cases j; exact subset_union_right; exact subset_union_left
  have h₂ : g.pair r a i ⊆ g.fan r a :=
    by cases i; exact subset_union_left; exact subset_union_right
  exact h₁.trans h₂

theorem branch_group (r : ℝ) (a i j : Bool) : g.branch r a i j ⊆ g.group r i j := by
  cases a
  · exact subset_union_right
  exact subset_union_left.trans subset_union_left

theorem sweep_zero (r : ℝ) (i j : Bool) : g.sweep r i j 0 0 = g.disk r i j := by
  ext z
  rw [sweep,mem_ofPred_eq,tube_singleton,Complex.ofReal_zero,disk,
    mem_ball,dist_zero_right,mem_ball,dist_eq_norm]

theorem x_center (r : ℝ) (i j : Bool) (z : ℂ) :
    (z - g.center r i j).re = z.re + g.anchor i := by
  simp only [center,Complex.sub_re,sub_neg_eq_add]

theorem y_center (r : ℝ) (i j : Bool) (z : ℂ) :
    |(z - g.center r i j).im| = |g.v r i j z - g.rad j| := by
  cases j
  · simp only [center,Complex.sub_im,v,Bool.false_eq_true,↓reduceIte,← sub_sub]
  simp only [center,Complex.sub_im,v,↓reduceIte]
  rw [← abs_neg (z.im - _)]
  congr 1
  ring

theorem arms_disjoint (r : ℝ) (i j : Bool) :
    Disjoint (g.negative r i j) (g.positive r i j) := by
  apply disjoint_left.mpr
  rintro z ⟨hl,hd⟩ ⟨hu,_⟩
  apply hd
  rw [← g.sweep_zero]
  exact ⟨hl.1,hu.2.1,hl.2.2⟩

theorem branch_disjoint (r : ℝ) (i j : Bool) :
    Disjoint (g.branch r true i j) (g.branch r false i j) := by
  cases i
  · exact g.arms_disjoint _ _ _
  exact (g.arms_disjoint _ _ _).symm

variable {g} {r : ℝ} {a i j : Bool} {z : ℂ}

namespace Valid
variable (h : g.Valid)
include h

theorem near_branch (hr : r ∈ Icc g.N (2*g.N))
    (ha : z ∈ g.side a) (hd : z ∉ g.J r)
    (hu : g.u i z ≤ 3*g.rad j/2) (hv : g.v r i j z ∈ Ioo 0 (2*g.rad j)) :
    z ∈ g.branch r a i j := by
  have hh := (h.rad_bounds j).2
  have hy : |g.v r i j z| ≤ g.N/4 := by
    rw [abs_of_pos hv.1]
    linarith only [hh,hv.2,h.scale]
  have hx := h.signed_side ha ((h.near_level hr hy).trans
    (by linarith only [h.scale])) (show g.u i z ≤ g.N by linarith only [hu,hh,h.scale])
  have h₁ : |(z - g.center r i j).im| < g.rad j := by
    rw [g.y_center,abs_lt]
    exact ⟨by linarith only [hv.1],by linarith only [hv.2]⟩
  have h₂ : |(z - g.center r i j).re| ≤ 3*g.rad j/2 := by rwa [g.x_center,← g.u_abs]
  have hz := (chord_pos h₁)
  have h₀ : z ∉ g.disk r i j := fun h' => hd (g.disk_joint r i j h')
  rw [← g.x_center r i j z] at hx
  by_cases he : a = i
  · rw [ite_eq_left he] at hx
    rw [branch,ite_eq_left he]
    exact ⟨⟨h₁,by linarith only [hz,hx],
      by linarith only [hz,(abs_le.mp h₂).2,h.rad_pos j]⟩,h₀⟩
  rw [ite_eq_right he] at hx
  rw [branch,ite_eq_right he]
  exact ⟨⟨h₁,by linarith only [hz,(abs_le.mp h₂).1,h.rad_pos j],
    by linarith only [hz,hx]⟩,h₀⟩

theorem keep_fan (hr : r ∈ Icc g.N (2*g.N)) (hφ : g.φ = g.floorCurve) (a : Bool) :
    g.keep r a ∪ g.guard r a ⊆ g.fan r a := by
  rintro z (hz|hz)
  · obtain ⟨i,j,hc⟩ := hz.2
    have hu : g.u i z ≤ 3*g.rad j/2 := by linarith only [hc.1,h.rad_pos j]
    have hv := (h.active_depth hr hφ i j hz.1.2.1 (h.close_level hr hc) hu).1
    exact g.branch_fan r a i j (h.near_branch hr hz.1.1 hz.1.2.2.1 hu
      ⟨hv,by linarith only [(abs_le.mp hc.2).2,h.rad_pos j]⟩)
  obtain ⟨ha,hd⟩ := h.guard_side hr hz
  obtain ⟨_,i,j,w,hw,he⟩ := hz
  obtain ⟨hu,hv⟩ := h.strip_guard hr hφ hw he
  exact g.branch_fan r a i j (h.near_branch hr ha hd hu hv)

end Valid
end UniqueCFT.Entropy.Sweep.Inner.Far.Column
end
