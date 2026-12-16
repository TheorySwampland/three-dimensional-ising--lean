module

public import UniqueCFT.Geometry.Pulse.LayerInterval
public import UniqueCFT.Geometry.Pulse.Tilt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A flat interval with a positive horizontal buffer on both sides of
the lift. The chosen tilt is uniform over all subsequent perturbations
of the four sides of the planar rectangle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse

open Set Filter Wedge
open scoped Topology

variable {a L β : ℝ} {i j : Rails a L}

structure NotchInterval (i j : Rails a L) (β : ℝ) where
  b : ℝ
  d : ℝ
  c : ℝ
  m : ℝ
  positive : 0 < β
  buffer : 0 < m
  length : b + 16*m < d
  flat : Icc b d ⊆ Ioo 0 L ∩ {x | i.g x = c}
  range : ∀ x, j.g x ≠ i.g x → x ∈ Ioo (b+8*m) (d-8*m)
  fixed : i.k = j.k
  mono : i.g ≤ j.g
  height : ∀ x, j.g x ≤ i.g x + β
  margin : Layer.Margin i β

theorem notch_interval (hβ : 0 < β) (hm : Layer.Margin i β) (hk : i.k = j.k)
    (h : Layer.Single L β i.g j.g) : Nonempty (NotchInterval i j β) := by
  obtain ⟨c,b,d,hs,hf⟩ := h.flat
  obtain ⟨x,hx⟩ := h.changes
  let K := closure {y | j.g y ≠ i.g y}
  have hh : IsCompact K := isCompact_Icc.of_isClosed_subset isClosed_closure
    (hs.trans Ioo_subset_Icc_self)
  have hn : K.Nonempty := ⟨x,subset_closure hx⟩
  obtain ⟨u,hu⟩ := hh.exists_isLeast hn
  obtain ⟨v,hv⟩ := hh.exists_isGreatest hn
  let m := min (u-b) (d-v) / 16
  have ht₁ := (hs hu.1).1
  have ht₂ := (hs hv.1).2
  have ht : 0 < m := div_pos (lt_min (sub_pos.mpr ht₁) (sub_pos.mpr ht₂)) (by norm_num)
  have h₁ : b + 8*m < u := by
    unfold m
    linarith only [ht₁,min_le_left (u-b) (d-v)]
  have h₂ : v < d - 8*m := by
    unfold m
    linarith only [ht₂,min_le_right (u-b) (d-v)]
  refine ⟨b,d,c,m,hβ,ht,by linarith only [h₁,h₂,hu.2 hv.1],hf,?_,hk,h.mono,h.height,hm⟩
  intro y hy
  have hy' : y ∈ K := subset_closure hy
  exact ⟨h₁.trans_le (hu.2 hy'),(hv.2 hy').trans_lt h₂⟩

namespace NotchInterval

variable (w : NotchInterval i j β)

theorem ends : 0 < w.b ∧ w.d < L := by
  have he : w.b ≤ w.d := by linarith only [w.buffer,w.length]
  exact ⟨(w.flat (left_mem_Icc.mpr he)).1.1,(w.flat (right_mem_Icc.mpr he)).1.2⟩

theorem flat_at {x : ℝ} (hx : x ∈ Icc w.b w.d) : i.g x = w.c := (w.flat hx).2

theorem range_flat {x : ℝ} (hx : j.g x ≠ i.g x) : i.g x = w.c := by
  obtain ⟨h₁,h₂⟩ := w.range x hx
  exact w.flat_at ⟨by linarith only [h₁,w.buffer],by linarith only [h₂,w.buffer]⟩

theorem relative_bound : ∃ C : ℝ, 0 < C ∧ ∀ x, |i.g x-w.c| ≤ C := by
  obtain ⟨B,hB⟩ := i.bounded_g
  refine ⟨|B|+|w.c|+1,by positivity,fun x => ?_⟩
  exact (abs_sub _ _).trans ((add_le_add ((hB x).trans (le_abs_self B)) le_rfl).trans
    (le_add_of_nonneg_right zero_le_one))

end NotchInterval

/-- The small tilt keeps the long rectangle well inside the plateau. -/
structure NotchScale (w : NotchInterval i j β) where
  r : ℝ
  positive : 0 < r
  shallow : r < 1
  narrow : 16*(r*β) < w.m
  margin : ∀ x, r^2 * (72*β) * |i.g x-w.c| < w.m^2 / 2
  tail : r^2 * (72*β) * (a + |w.c| + 72*β) < w.m^2 / 2

theorem NotchInterval.scale (w : NotchInterval i j β) : Nonempty (NotchScale w) := by
  obtain ⟨C,_,hC⟩ := w.relative_bound
  have hβ := w.positive
  have hm := w.buffer
  have hh : IsOpen {r : ℝ | r < 1 ∧ 16*(r*β) < w.m ∧
      r^2*(72*β)*C < w.m^2/2 ∧ r^2*(72*β)*(a+|w.c|+72*β) < w.m^2/2} := by
    simp only [ofPred_and]
    refine IsOpen.inter ?_ (IsOpen.inter ?_ (IsOpen.inter ?_ ?_)) <;>
      exact isOpen_lt (by fun_prop) continuous_const
  obtain ⟨r,hr,h₁,h₂,h₃,h₄⟩ := (eventually_mem_nhdsWithin.and
    ((hh.eventually_mem (by simp [hm, sq_pos_of_pos hm] : (0 : ℝ) ∈ _)).filter_mono
      nhdsWithin_le_nhds) :
      ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r < 1 ∧ 16*(r*β) < w.m ∧
        r^2*(72*β)*C < w.m^2/2 ∧ r^2*(72*β)*(a+|w.c|+72*β) < w.m^2/2).exists
  exact ⟨r,hr,h₁,h₂,fun x => lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hC x) (by positivity)) h₃,h₄⟩

end UniqueCFT.Geometry.Pulse
end
