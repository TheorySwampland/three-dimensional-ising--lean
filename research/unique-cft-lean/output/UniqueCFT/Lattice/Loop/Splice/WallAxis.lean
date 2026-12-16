module

public import UniqueCFT.Lattice.Loop.Splice.Wall
import Mathlib.Tactic.Linarith

/-! Near either terminal disk the folded coordinate is its Cartesian
part. The open representative of the support has no axial point
outside the original disk, including after filling omitted seams. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Metric Narrow Anchor Curve Geometry.Collar.Chart
open Filter
open scoped Topology

namespace Wall

variable {g : Bend} {r b L ρ δ : ℝ} (w : Wall g r b L ρ δ) {z : ℂ}

private theorem local_upper (hz : z ∈ closure (w.U ∪ w.V ∪ ball 0 r))
    (hx : |line r z| < 2*ρ) :
    line r z = min z.re z.im ∧ z.re ≤ r ∧ z.im ≤ r := by
  let C := {v : ℂ | 2*ρ ≤ |line r v|} ∪
    ({v : ℂ | line r v = min v.re v.im} ∩
      ({v : ℂ | v.re ≤ r} ∩ {v : ℂ | v.im ≤ r}))
  have hl : Continuous (line r) := by unfold line; fun_prop
  have hc : IsClosed C := (isClosed_le continuous_const hl.abs).union
    ((isClosed_eq hl (Complex.continuous_re.min Complex.continuous_im)).inter
      ((isClosed_le Complex.continuous_re continuous_const).inter
        (isClosed_le Complex.continuous_im continuous_const)))
  refine (show z ∈ C from closure_minimal ?_ hc hz).resolve_left hx.not_ge
  intro v hv
  rcases le_or_gt (2*ρ) |line r v| with he|he
  · exact .inl he
  have hv' : v ∈ support g r b (2*L) := hv.imp_left fun h => w.locality v h he.le
  obtain ⟨j,hj,_,ht⟩ := w.base.local_cap hv' he.le
  have hu : along j v ≤ r := by
    apply le_of_not_gt
    intro hh
    linarith only [ht,sq_nonneg (cross j v),sq_nonneg (along j v-r),
      mul_nonneg g.total.le (sub_nonneg.mpr hh.le)]
  have hk : cross j v ≤ r := hj.trans_le
    ((le_abs_self _).trans (he.le.trans (by linarith only [w.base.span,w.base.radius])))
  have hm : line r v ≤ min v.re v.im := min_le_left _ _
  apply Or.inr
  cases j
  · exact ⟨hm.antisymm ((min_le_left _ _).trans_eq hj),hk,hu⟩
  exact ⟨hm.antisymm ((min_le_right _ _).trans_eq hj),hu,hk⟩

theorem local_cross (hz : z ∈ closure (w.U ∪ w.V ∪ ball 0 r))
    (hx : |line r z| < 2*ρ) : line r z = min z.re z.im :=
  (w.local_upper hz hx).1

theorem axis_inside (hz : z ∈ interior (closure (w.U ∪ w.V ∪ ball 0 r)))
    (hx : line r z = 0) : ‖z‖ < r := by
  have hl : Continuous (line r) := by unfold line; fun_prop
  have hh : |line r z| < 2*ρ := by rw [hx,abs_zero]; exact mul_pos two_pos w.base.radius
  have hm := (w.local_cross (interior_subset hz) hh).symm.trans hx
  have ho := isOpen_interior.inter (isOpen_lt hl.abs (continuous_const (y := 2*ρ)))
    (s := interior (closure (w.U ∪ w.V ∪ ball 0 r)))
  have ht : Tendsto (fun t : ℝ => t • z) (𝓝[>] 1) (𝓝 z) := by
    have hct : Continuous (fun t : ℝ => t • z) := by fun_prop
    simpa only [one_smul] using ((hct.tendsto 1).mono_left
      (nhdsWithin_le_nhds (s := Ioi 1)))
  have hm1 : ∀ᶠ t in 𝓝[>] (1:ℝ), 1 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hv,he⟩ := (hm1.and (ht.eventually (ho.eventually_mem ⟨hz,hh⟩))).exists
  have ht₁ : 1 < t := ht'
  have ht₀ : 0 < t := zero_lt_one.trans ht₁
  obtain ⟨_,ha,hb⟩ := w.local_upper (interior_subset hv) he
  rw [Complex.smul_re,smul_eq_mul] at ha
  rw [Complex.smul_im,smul_eq_mul] at hb
  have hxy := le_min_iff.mp hm.ge
  have hn : ‖z‖ ≤ z.re + z.im := by
    simpa only [abs_of_nonneg hxy.1,abs_of_nonneg hxy.2] using
      Complex.norm_le_abs_re_add_abs_im z
  apply lt_of_mul_lt_mul_left _ ht₀.le
  have hr := mul_lt_mul_of_pos_right ht₁ w.base.reserve.pos
  rcases min_choice z.re z.im with h|h
  · rw [h] at hm
    rw [hm,zero_add] at hn
    exact (mul_le_mul_of_nonneg_left hn ht₀.le).trans_lt (hb.trans_lt (by linarith only [hr]))
  rw [h] at hm
  rw [hm,add_zero] at hn
  exact (mul_le_mul_of_nonneg_left hn ht₀.le).trans_lt (ha.trans_lt (by linarith only [hr]))

end Wall
end UniqueCFT.Entropy.Sweep.Splice
end
