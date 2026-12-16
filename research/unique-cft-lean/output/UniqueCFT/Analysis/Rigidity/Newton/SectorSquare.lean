module

public import UniqueCFT.Analysis.Rigidity.Newton.Sector
public import UniqueCFT.Analysis.Rigidity.Straighten
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Square coordinates and the common boundary of adjacent sectors.
The distance from a point to a corner of its own square is at most
twice its distance to a point of any other sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton.Sector

open Set

variable {r d u w t : ℝ} {i j : Sector}

theorem zero_point (i : Sector) (u : ℝ) : i.point 0 u = 0 := by
  simp [point]

theorem point_norm (i : Sector) (hr : 0 ≤ r) (hu : u ∈ Icc (-1:ℝ) 1) :
    ‖i.point r u‖ = r := by
  have ha := (abs_le.mpr hu : |u| ≤ 1)
  have hb := mul_le_of_le_one_right hr ha
  rcases i with ⟨b,e⟩
  cases b <;> cases e <;> simp [point,Prod.norm_def,Real.norm_eq_abs,
    abs_of_nonneg hr,max_eq_left hb,max_eq_right hb]

theorem point_dist (i : Sector) (r d u w : ℝ) :
    ‖i.point r u - i.point d w‖ = max |r-d| |r*u-d*w| := by
  have he : |-r + d| = |r-d| := by rw [add_comm,← sub_eq_add_neg,abs_sub_comm]
  rcases i with ⟨b,e⟩
  cases b <;> cases e <;> simp [point,Prod.norm_def,Real.norm_eq_abs,he,max_comm]

theorem point_angle (i : Sector) (hr : 0 ≤ r) (u w : ℝ) :
    ‖i.point r u - i.point r w‖ = r*|u-w| := by
  rw [point_dist,sub_self,abs_zero,← mul_sub,max_eq_right (abs_nonneg _),abs_mul,
    abs_of_nonneg hr]

theorem smul_point (i : Sector) (t r u : ℝ) :
    t • i.point r u = i.point (t*r) u := by
  rcases i with ⟨b,e⟩
  cases b <;> cases e <;> simp [point,smul_eq_mul,mul_assoc]

private def lead (i : Sector) (p : ℝ × ℝ) : ℝ :=
  let x := if i.1 then p.2 else p.1
  if i.2 then -x else x

private theorem lead_point (i : Sector) (r u : ℝ) : lead i (i.point r u) = r := by
  rcases i with ⟨b,e⟩
  cases b <;> cases e <;> simp [lead,point]

private theorem lead_away (h : i ≠ j) (hr : 0 ≤ r) (u : ℝ) :
    lead j (i.point r u) ≤ r*|u| := by
  have h₁ := mul_le_mul_of_nonneg_left (le_abs_self u) hr
  have h₂ := mul_le_mul_of_nonneg_left (neg_le_abs u) hr
  rw [mul_neg] at h₂
  have h₃ : -r ≤ r*|u| := (neg_nonpos.mpr hr).trans (mul_nonneg hr (abs_nonneg _))
  rcases i with ⟨b,e⟩
  rcases j with ⟨c,f⟩
  cases b <;> cases e <;> cases c <;> cases f <;> simp [lead,point] at h ⊢ <;> assumption

private theorem lead_gap (j : Sector) (p q : ℝ × ℝ) :
    lead j q - lead j p ≤ ‖p-q‖ := by
  have h₁ : |p.1-q.1| ≤ ‖p-q‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (p-q)
  have h₂ : |p.2-q.2| ≤ ‖p-q‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_snd_le (p-q)
  rcases j with ⟨b,e⟩
  cases b <;> cases e <;> simp [lead] <;>
    linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,(abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem seam_gap (h : i ≠ j) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hu : u ∈ Icc (-1:ℝ) 1) (hw : w ∈ Icc (-1:ℝ) 1) :
    r*(1-|u|) ≤ 2*‖i.point r u - j.point d w‖ := by
  have hh := norm_sub_norm_le (i.point r u) (j.point d w)
  rw [point_norm i hr hu,point_norm j hd hw] at hh
  have ht := lead_gap j (i.point r u) (j.point d w)
  rw [lead_point] at ht
  linarith only [hh,ht,lead_away h hr u]

private theorem axis_sign (x : ℝ) : ∃ b : Bool, (if b then -|x| else |x|) = x := by
  rcases le_total 0 x with h|h
  · exact ⟨false,abs_of_nonneg h⟩
  exact ⟨true,neg_eq_iff_eq_neg.mpr (abs_of_nonpos h)⟩

private theorem axis_angle {x : ℝ} (h : |x| ≤ r) : ∃ u ∈ Icc (-1:ℝ) 1, r*u = x := by
  rcases ((abs_nonneg x).trans h).eq_or_lt with hr|hr
  · exact ⟨0,⟨by norm_num,zero_le_one⟩,by rw [mul_zero,abs_nonpos_iff.mp (h.trans_eq hr.symm)]⟩
  exact ⟨x/r,abs_le.mp (by rw [abs_div,abs_of_pos hr]; exact (div_le_one hr).mpr h),
    mul_div_cancel₀ x hr.ne'⟩

theorem covers (x : ℝ × ℝ) :
    ∃ i : Sector, ∃ u ∈ Icc (-1:ℝ) 1, i.point ‖x‖ u = x := by
  rcases x with ⟨x,y⟩
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
  rcases le_total |x| |y| with h|h
  · obtain ⟨e,he⟩ := axis_sign y
    obtain ⟨u,hu,hx⟩ := axis_angle h
    refine ⟨(true,e),u,hu,?_⟩
    rw [max_eq_right h]
    exact Prod.ext hx he
  obtain ⟨e,he⟩ := axis_sign x
  obtain ⟨u,hu,hy⟩ := axis_angle h
  refine ⟨(false,e),u,hu,?_⟩
  rw [max_eq_left h]
  exact Prod.ext he hy

end UniqueCFT.Rigidity.Newton.Sector
end
