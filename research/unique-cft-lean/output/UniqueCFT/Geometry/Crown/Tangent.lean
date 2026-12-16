module

public import UniqueCFT.Geometry.Crown.Remote
import Mathlib.Tactic.Linarith

/-! Both the retained wings and the transverse guards fit into the
two arms of the interior tangent disk. The upper margin on each
guard follows from the strict support bound at the cutting band. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Metric
variable {g : Layout} {i j : Bool} {z w : ℂ}

theorem local_control (h : z ∈ g.endWing i j) :
    |g.offset j z| ≤ 8*g.d/5 ∧ |z.im| ≤ 8*g.d/5 := by
  obtain ⟨hx,hy,hz⟩ := retained_location h.1
  rw [g.offset_abs_of_pos _ _ h.2]
  exact ⟨hx,abs_le.mpr ⟨hy,by linarith only [hz,g.d_pos]⟩⟩

private theorem small_product {x a : ℝ} (hx : |x| ≤ 8*g.d/5) (ha : 0 ≤ a)
    (hb : a ≤ 1/16) : |a*x| ≤ g.d/10 := by
  rw [abs_mul,abs_of_nonneg ha]
  linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_right hb g.d_pos.le]

theorem local_error (h : z ∈ g.endWing i j) :
    |g.along j z - g.offset j z| ≤ g.d/5 ∧ |g.above j z - z.im| ≤ g.d/5 := by
  obtain ⟨hx,hy⟩ := local_control h
  have hc : 1-g.c ≤ 1/16 := by linarith only [g.cosine]
  obtain ⟨h₁,h₂⟩ := abs_le.mp (small_product hx (sub_nonneg.mpr g.upper) hc)
  obtain ⟨h₃,h₄⟩ := abs_le.mp (small_product hy g.sine g.small)
  obtain ⟨h₅,h₆⟩ := abs_le.mp (small_product hy (sub_nonneg.mpr g.upper) hc)
  obtain ⟨h₇,h₈⟩ := abs_le.mp (small_product hx g.sine g.small)
  rw [along,above,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [h₁,h₂,h₃,h₄]
  · constructor <;> linarith only [h₅,h₆,h₇,h₈]

theorem local_deep (h : z ∈ g.endWing i j) (hd : 6*g.d/5 ≤ g.depth i z) :
    g.d ≤ axis i (g.along j z) := by
  obtain ⟨hl,hr⟩ := abs_le.mp (local_error h).1
  rw [g.offset_abs_of_pos _ _ h.2] at hl hr
  cases i
  · change _ ≤ -(|z.re|-g.X) at hd
    change g.d ≤ -g.along j z
    linarith only [hd,hr]
  · change _ ≤ |z.re|-g.X at hd
    change g.d ≤ g.along j z
    linarith only [hd,hl]

theorem guard_above (h : z ∈ g.guard i) (hj : 0 < axis j z.re) :
    g.above j z < 0 := by
  obtain ⟨_,k,w,hw,hd⟩ := h
  have hk : |g.offset k z| ≤ 2*g.d := by
    have he := (abs_sub_abs_le_abs_sub _ _).trans (g.offset_dist k z w)
    linarith only [he,hd,hw.2.1.2,g.thin,g.d_pos]
  have hk' := axis_positive hk
  have he : j = k := by
    cases j <;> cases k <;> first | rfl | simp [axis] at hj hk'; linarith
  subst k
  have hm : w ∈ g.endWing i j :=
    ⟨Or.inl (g.band_keep i j hw),axis_positive (hw.2.1.2.trans (by linarith only [g.d_pos]))⟩
  have ht := local_deep hm (by linarith only [band_depth hw,g.d_pos])
  have hh' := (hw.1.1.2 j).2 (ht.trans (axis_le _ _))
  linarith only [hd,(abs_le.mp (g.above_dist j z w)).2,hh',g.positive]

theorem end_sign (h : z ∈ g.endWing i j) : 0 ≤ axis i (g.along j z) := by
  rcases h.1 with hk|hg
  · cases i
    · exact neg_nonneg.mpr ((show g.middle z from hk.1.2.2.2).2 j)
    · change 0 ≤ g.along j z
      have hm : ¬g.middle z := hk.1.2.2.2
      by_contra! hh
      refine hm ⟨(keep_location hk).2.1,fun k => ?_⟩
      by_cases he : k = j
      · exact he.symm ▸ hh.le
      · have hx : axis k z.re < 0 := by
          have he' : k = !j := by cases k <;> cases j <;> simp_all
          rw [he',axis_neg]
          exact neg_neg_of_pos h.2
        have ht : g.offset k z ≤ -(10*g.d) := by
          rw [offset]
          linarith only [hx,g.wide]
        rw [along]
        linarith only [mul_le_mul_of_nonneg_left ht g.c_pos.le,
          mul_le_mul_of_nonneg_left (keep_location hk).2.1 g.sine,
          mul_le_mul_of_nonneg_right g.cosine g.d_pos.le,g.sd,g.d_pos]
  · exact g.d_pos.le.trans (local_deep h (guard_depth hg).1.le)

theorem end_bounds (h : z ∈ g.endWing i j) :
    |g.along j z| < 2*g.d ∧ |g.above j z + g.d| < g.d ∧ z ∉ g.disk j := by
  obtain ⟨hx,hy⟩ := local_control h
  obtain ⟨he,hf⟩ := local_error h
  have hb : g.above j z < 0 := h.1.elim
    (fun hk => above_neg hk.1.1 j) (fun hg => guard_above hg h.2)
  refine ⟨?_,?_,?_⟩
  · rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2,(abs_le.mp he).1,
      (abs_le.mp he).2,g.d_pos]
  · rw [abs_lt]
    constructor <;> linarith only [(abs_le.mp hy).1,(abs_le.mp hf).1,hb,g.d_pos]
  · intro hd
    have hj : z ∈ g.joint := by
      cases j
      · exact Or.inr hd
      · exact Or.inl hd
    exact h.1.elim (fun hk => hk.1.2.1 hj)
      (fun hg => Set.disjoint_left.mp (g.guard_separated i).disjoint hg (Or.inr hj))

end UniqueCFT.Geometry.Crown.Layout
end
