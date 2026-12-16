module

public import UniqueCFT.Entropy.Loop.Turn.Base
public import UniqueCFT.Entropy.Loop.Turn.Shell
public import UniqueCFT.Entropy.Loop.Turn.Joint
public import UniqueCFT.Entropy.Loop.TorqueBracket
import Mathlib.Tactic.Linarith

/-! The two histories of the turn fit the physical pressure comparison.
Above the last swept level the left shoulder is already present. Below
the baseline the tapered panel stays in the cone excluding the added
shoulder. Between them the order of arrival is exactly the roof order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Real Set

variable {R δ t u x : ℝ} {time : ℂ → ℝ} {z w : ℂ}

private theorem initial_nonneg (hR : 0 < R) (hx : 0 ≤ x) :
    0 ≤ roof R 0 x := by
  have hh := initial hR
  have he := (component_graph hh hx).1 0 (left_mem_Icc.mpr hh.beta.1.le)
  rw [component_eq,zero_add,sin_zero,cos_zero] at he
  unfold roof
  linarith only [he]

theorem left_at (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hx : 0 < along w) (hy : roof R t (along w) < down w) :
    w ∈ rotation (Circle.exp (-t)) ⁻¹' left (radius R t) (incline t) := by
  rw [← mark_eq w]
  exact (mem_left (h.angle ht) hx.le (down w)).mpr hy

theorem joint_outside (h : Range R δ) (ht : t ∈ Icc 0 δ) (hu : 0 < u)
    (hx : 0 < along w) (hl : -along w < down w) (hy : down w ≤ roof R t (along w)) :
    w ∉ rotation (Circle.exp (-t)) ⁻¹' joint (radius R t) (incline t) u (incline t) := by
  rw [← mark_eq w]
  exact fun hw => hy.not_gt ((joint_iff (h.angle ht) hu hx hl).mp hw)

theorem sandwiched (h : Range R δ) (ht : t ∈ Ioo 0 δ) (hu : 0 < u)
    (hord : ∀ x ∈ Ioo 0 (64*R), StrictMonoOn (fun r => roof R r x) (Icc 0 δ))
    (hz : time z = -t)
    (hw : ∀ w ∈ shell R δ, -time w ∈ Ioo 0 δ ∧ roof R (-time w) (-w.re) = -w.im) :
    Panel.Sandwiched (shell R δ) ((panel h.positive).doubleStage (64*R))
      ((panel h.positive).doubleRoom (64*R)) time z
      (rotation (Circle.exp (-t)) ⁻¹' left (radius R t) (incline t))
      (rotation (Circle.exp (-t)) ⁻¹' joint (radius R t) (incline t) u (incline t)) := by
  have ht' := Ioo_subset_Icc_self ht
  constructor
  · rintro w (⟨⟨hx,hx',hy,_⟩,hn⟩ | ⟨hm,hp⟩)
    · have ha : along w ∈ Ioo 0 (64*R) := ⟨hx,hx'⟩
      apply left_at h ht' ha.1
      apply lt_of_lt_of_le (hord (along w) ha ht' (right_mem_Icc.mpr h.width.le) ht.2)
      apply le_of_not_gt
      intro hh
      apply hn
      change 0 < down w - base R (along w) at hy
      rw [base_eq R ha.1.le] at hy
      exact ⟨ha,sub_pos.mp hy,hh⟩
    · obtain ⟨hw',he⟩ := hw w hm
      apply left_at h ht' hm.1.1
      have ht'' : t < -time w := by linarith only [hz,hp]
      exact (hord _ hm.1 ht' (Ioo_subset_Icc_self hw') ht'').trans_eq he
  rintro w (⟨⟨hx,hx',hy,hy'⟩,hn⟩ | ⟨hm,hp⟩)
  · have ha : along w ∈ Ioo 0 (64*R) := ⟨hx,hx'⟩
    have hb : offset R w ≤ 0 := le_of_not_gt fun he => hn ⟨hx,hx',he,hy'⟩
    have hc : (panel h.positive).scale (64*R) w ≤ along w := min_le_left _ _
    have hd := initial_nonneg h.positive ha.1.le
    change -(panel h.positive).scale (64*R) w < offset R w at hy
    rw [offset,base_eq R ha.1.le] at hy hb
    apply joint_outside h ht' hu ha.1 (by linarith only [hy,hc,hd])
    exact (sub_nonpos.mp hb).trans (hord _ ha (left_mem_Icc.mpr h.width.le) ht' ht.1).le
  obtain ⟨hw',he⟩ := hw w hm
  have ha : 0 < along w := hm.1.1
  have hb : 0 < down w := (initial_nonneg h.positive ha.le).trans_lt hm.2.1
  apply joint_outside h ht' hu ha ((neg_lt_zero.mpr ha).trans hb)
  change -time w < -time z at hp
  have ht'' : -time w < t := by linarith only [hz,hp]
  exact (he.symm.trans_lt (hord _ hm.1 (Ioo_subset_Icc_self hw') ht' ht'')).le

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
