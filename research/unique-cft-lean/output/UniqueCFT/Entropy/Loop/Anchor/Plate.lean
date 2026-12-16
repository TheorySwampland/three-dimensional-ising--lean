module

public import UniqueCFT.Entropy.Loop.Anchor.Clock
public import UniqueCFT.Entropy.Loop.Anchor.Split
import Mathlib.Tactic.Linarith

/-! Fixed regions on the two sides of the moving circular junction.
In lattice units the smaller of the two extreme radii is T/8.
The swept set uses both endpoints of the radius interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Anchor

open Set Real MeasureTheory Metric

variable {z : ℂ} {r s : ℝ}

theorem pole_below (h : dist z (pole r) < r) :
    |z.re| < r ∧ -2*r < z.im ∧ z.im < 0 := by
  rw [dist_eq_norm] at h
  have hx := (Complex.abs_re_le_norm _).trans_lt h
  have hy := abs_lt.mp ((Complex.abs_im_le_norm _).trans_lt h)
  simp only [Complex.sub_re,Complex.sub_im,pole,sub_zero] at hx hy
  exact ⟨hx,by linarith only [hy.1],by linarith only [hy.2]⟩

theorem pole_mono (hr : 0 < r) (h : dist z (pole r) < r) (hs : r ≤ s) :
    dist z (pole s) < s := by
  have hz := (pole_below h).2.2
  exact (radiusAt_lt hz (hr.trans_le hs)).mp (((radiusAt_lt hz hr).mpr h).trans_le hs)

namespace Bend
variable (g : Bend)

def strip : Set ℂ := {z | z.re ∈ Ioo 0 g.X}

def active : Set ℂ := {z ∈ g.core | g.clock z ∈ Icc (g.T/8) (7*g.T/8)}

def plate : Set ℂ := {z ∈ g.box |
  (z.re ≤ 0 ∧ dist z (pole (g.T/8)) < g.T/8) ∨
  (g.X ≤ z.re ∧ 7*g.T/8 ≤ dist (g.rev z) (pole (7*g.T/8))) ∨
  (z ∈ g.strip ∧ (z.im ≤ -g.Y ∨ g.clock z < g.T/8))}

theorem core_measurable : MeasurableSet g.core :=
  (Complex.measurable_re measurableSet_Ioo).inter (Complex.measurable_im measurableSet_Ioo)

theorem window_active : Window g.active := by
  refine ⟨g.core_measurable.inter (g.measurable_clock measurableSet_Icc),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨g.X + g.Y,fun z hz => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans (add_le_add
    ((abs_of_pos hz.1.1.1).trans_le hz.1.1.2.le) ?_)
  rw [abs_of_neg hz.1.2.2]
  linarith only [hz.1.2.1]

theorem window_plate : Window g.plate := by
  have hb : MeasurableSet g.box :=
    (measurableSet_le measurable_const Complex.measurable_re).inter
      ((measurableSet_le Complex.measurable_re measurable_const).inter
        ((measurableSet_lt measurable_const Complex.measurable_im).inter
          (measurableSet_lt Complex.measurable_im measurable_const)))
  have hi : MeasurableSet g.strip := Complex.measurable_re measurableSet_Ioo
  refine ⟨hb.inter (((measurableSet_le Complex.measurable_re measurable_const).inter
    (measurableSet_lt (measurable_id.dist measurable_const) measurable_const)).union
      (((measurableSet_le measurable_const Complex.measurable_re).inter
      (measurableSet_le measurable_const (g.measurable_rev.dist measurable_const))).union
      (hi.inter ((measurableSet_le Complex.measurable_im measurable_const).union
        (measurableSet_lt g.measurable_clock measurable_const))))),?_⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨g.L,fun z hz => ?_⟩
  refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
  have hx := abs_le.mpr (show -(g.X+6*g.d) ≤ z.re ∧ z.re ≤ g.X+6*g.d from
    ⟨by linarith only [hz.1.1,g.radius,g.wide],hz.1.2.1⟩)
  rw [abs_of_neg hz.1.2.2.2]
  linarith only [hx,hz.1.2.2.1,g.radius,g.length]

theorem window_upper : Window (g.flip g.plate) := by
  refine ⟨g.window_plate.measurable.preimage g.measurable_rev,?_⟩
  obtain ⟨R,hR⟩ := g.window_plate.bounded.exists_norm_le
  let p : ℂ := ⟨g.X,-g.Y⟩
  refine isBounded_iff_forall_norm_le.mpr ⟨‖p‖+R,fun z hz => ?_⟩
  have hh := norm_sub_le p (p-z)
  rw [sub_sub_cancel] at hh
  exact hh.trans (add_le_add le_rfl (hR _ hz))

theorem flip_active : g.flip g.active = g.active := by
  ext z
  change (g.rev z ∈ g.core ∧ g.clock (g.rev z) ∈ Icc (g.T/8) (7*g.T/8)) ↔
    z ∈ g.core ∧ g.clock z ∈ Icc (g.T/8) (7*g.T/8)
  have he : g.rev z ∈ g.core ↔ z ∈ g.core :=
    ⟨fun h => by simpa using g.rev_core h,g.rev_core⟩
  rw [he]
  refine and_congr_right fun hz => ?_
  rw [g.clock_rev hz,mem_Icc,mem_Icc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith only [h₁,h₂]

theorem active_box : g.active ⊆ g.box := by
  rintro z ⟨⟨⟨hx,hx'⟩,hy,hy'⟩,_⟩
  exact ⟨by linarith only [hx,g.radius],by linarith only [hx',g.radius],
    by linarith only [hy,g.short,g.radius],hy'⟩

theorem active_plate : Disjoint g.active g.plate := by
  refine disjoint_left.mpr fun z hz hk => ?_
  rcases hk.2 with hl|hr|hm
  · exact hz.1.1.1.not_ge hl.1
  · exact hz.1.1.2.not_ge hr.1
  exact hm.2.elim hz.1.2.1.not_ge hz.2.1.not_gt

theorem pivot_small (hx : 0 < z.re) (hx' : z.re ≤ g.d) (hy : -2*g.d ≤ z.im) :
    g.pivot z ≤ g.T/8 := by
  have ht : z.re * cos g.α / sin g.α ≤ g.T/48 := by
    rw [div_le_iff₀ g.sine]
    linarith only [mul_le_of_le_one_right hx.le (cos_le_one g.α),hx',g.narrow,g.span]
  rw [pivot]
  linarith only [ht,hy,g.narrow,g.flat,g.radius]

theorem tangent : g.disk ⊆ g.plate := by
  intro z hz
  rw [Layout.disk_eq,mem_ball] at hz
  have hu : dist z (pole g.d) < g.d := hz
  obtain ⟨hx,hy,hy'⟩ := pole_below hu
  obtain ⟨ha,hb⟩ := abs_lt.mp hx
  have hd : g.d ≤ g.T/8 := by linarith only [g.narrow,g.flat,g.radius]
  have hh := pole_mono g.radius hu hd
  refine ⟨⟨by linarith only [ha,g.radius],by linarith only [hb,g.radius,g.wide],hy,hy'⟩,?_⟩
  rcases le_or_gt z.re 0 with h|h
  · exact Or.inl ⟨h,hh⟩
  have hx' : z.re ∈ Ioo 0 g.X := ⟨h,by linarith only [hb,g.narrow,g.radius]⟩
  refine Or.inr (Or.inr ⟨hx',or_iff_not_imp_left.mpr (fun hm => ?_)⟩)
  have hc : z ∈ g.core := ⟨hx',lt_of_not_ge hm,hy'⟩
  exact (g.left hc (g.pivot_small h hb.le hy.le)).1.mpr
    ((radiusAt_lt hy' (lt_of_lt_of_le g.radius hd)).mpr hh)

end Bend
end UniqueCFT.Entropy.Sweep.Anchor
end
