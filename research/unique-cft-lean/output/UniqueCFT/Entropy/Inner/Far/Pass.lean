module

public import UniqueCFT.Entropy.Inner.Far.Top
public import UniqueCFT.Entropy.Inner.Far.Frame
public import UniqueCFT.Entropy.Inner.Chart
public import UniqueCFT.Entropy.Inner.Null
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected roots of the vertical sweep. Their clock can be read
from the upper semicircle. The small disks at the two remote cuts
never touch any selected root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Far

open Set Metric Real MeasureTheory

def pass (r : ℝ) (x : ℝ × ℝ) : ℂ := Complex.mk (-(r * sin x.2)) (r * (cos x.2 - 1) + x.1)

def clock (r : ℝ) (z : ℂ) := z.im + r - chord r z.re

def sectionArc (β b : ℝ) := Ioc b (min (2*b) (β/4))

theorem pass_continuous (r : ℝ) : Continuous (pass r) :=
  Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_const.mul (continuous_sin.comp continuous_snd)).neg.prodMk
      ((continuous_const.mul ((continuous_cos.comp continuous_snd).sub continuous_const)).add
        continuous_fst))

theorem clock_continuous (r : ℝ) : Continuous (clock r) :=
  (Complex.continuous_im.add continuous_const).sub ((continuous_chord r).comp Complex.continuous_re)

theorem pass_align (r p θ : ℝ) : align r p (pass r (p,θ)) = capPoint r 0 θ := by
  apply Complex.ext <;> simp only [align,pass,capPoint] <;> ring

variable {r θ p t : ℝ} {g : Column}

theorem clock_pass (hr : 0 < r) (hθ : θ ∈ Icc 0 (π/2)) (p : ℝ) :
    clock r (pass r (p,θ)) = p := by
  have hc := cos_nonneg_of_mem_Icc (x := θ)
    ⟨by linarith only [hθ.1,pi_pos],hθ.2⟩
  have he : chord r (-(r * sin θ)) = r * cos θ := by
    unfold chord
    rw [show r^2 - (-(r*sin θ))^2 = (r*cos θ)^2 by
      linarith only [congrArg (fun a => r^2*a) (sin_sq_add_cos_sq θ)],
      Real.sqrt_sq (mul_nonneg hr.le hc)]
  simp only [clock,pass,he]
  ring

theorem pass_radius (hr : 0 < r) (p θ : ℝ) :
    ‖pass r (p,θ) - up (p-r)‖ = r := by
  rw [← sq_eq_sq₀ (norm_nonneg _) hr.le, Complex.sq_norm, Complex.normSq_apply]
  simp only [pass,up,Complex.sub_re,Complex.sub_im]
  linarith only [congrArg (fun a => r^2*a) (sin_sq_add_cos_sq θ)]

namespace Column

def sweepBand (g : Column) := Ioo 0 g.ρ ×ˢ sectionArc g.β g.b

def track (g : Column) (r : ℝ) := pass r '' g.sweepBand

namespace Valid

variable (h : g.Valid)
include h

theorem section_angle (hθ : θ ∈ sectionArc g.β g.b) : θ ∈ Icc 0 (g.β/2) := by
  have hu := (le_min_iff.mp hθ.2).2
  exact ⟨h.edge.1.le.trans hθ.1.le,by linarith only [hu,h.aperture.1]⟩

theorem section_quarter (hθ : θ ∈ sectionArc g.β g.b) : θ ∈ Icc 0 (π/2) :=
  ⟨(h.section_angle hθ).1,(h.section_angle hθ).2.trans
    (by linarith only [h.angle.2])⟩

theorem pass_active (hr : 0 < r) (hθ : θ ∈ sectionArc g.β g.b) (p : ℝ) :
    pass r (p,θ) = g.active r p θ := by
  rw [active,Shoulder.point_rise hr.le h.half_range.2 (h.section_angle hθ)]
  apply Complex.ext <;> simp only [pass,up,Complex.add_re,Complex.add_im,Complex.neg_re,
    Complex.neg_im,Geometry.asComplex,Shoulder.rise] <;> ring

theorem pass_shifted (hr : 0 < r) (hθ : θ ∈ sectionArc g.β g.b) :
    pass r (p,θ) ∈ shifted g.β r t ↔ p < t := by
  have he (φ : ℝ) : above φ (align r t (pass r (p,θ))) =
      r * cos (φ-θ) + cos φ * (p-t) := by
    simp only [above,align,pass,cos_sub]
    ring
  rw [Far.shifted_iff h.half_range]
  constructor
  · intro hh
    have hh' := hh θ (h.section_angle hθ)
    rw [he, sub_self,cos_zero,mul_one] at hh'
    by_contra! htp
    exact hh'.not_ge (le_add_of_nonneg_right
      (mul_nonneg (h.cos_pos (h.section_angle hθ)).le (sub_nonneg.mpr htp)))
  intro hp φ hφ
  rw [he]
  exact (add_lt_of_neg_right _ (mul_neg_of_pos_of_neg (h.cos_pos hφ)
    (sub_neg.mpr hp))).trans_le (mul_le_of_le_one_right hr.le (cos_le_one _))

theorem pass_top (hr : r ∈ Icc g.N (2*g.N)) (hθ : θ ∈ sectionArc g.β g.b)
    (ht : t ≤ g.ρ) : pass r (p,θ) ∈ g.top r t ↔ p < t := by
  have hr' := h.scale.trans_le hr.1
  have hx : |-(pass r (p,θ)).re| ≤ 2*g.N := by
    simp only [pass,neg_neg,abs_mul,abs_of_pos hr']
    exact (mul_le_of_le_one_right hr'.le (abs_sin_le_one _)).trans hr.2
  have hh (i : Bool) : pass r (p,θ) ∉ g.bump r t i := by
    intro hz
    have he := abs_lt.mp (bump_extent i (g.bump_mono r i ht hz)).1
    have hu := abs_le.mp hx
    cases i <;> simp only [anchor,Bool.false_eq_true,ite_false,ite_true] at he <;>
      linarith only [he.1,he.2,hu.1,hu.2,h.scale,h.far_end,h.order_end,h.depth_le]
  simp only [top,mem_union,hh,or_false,h.pass_shifted hr' hθ]

theorem pass_inside (hr : r ∈ Icc g.N (2*g.N)) (hp : p ∈ Ioo 0 g.ρ)
    (hθ : θ ∈ sectionArc g.β g.b) : pass r (p,θ) ∈ g.U r := by
  have hr' := h.scale.trans_le hr.1
  have hx : |-(pass r (p,θ)).re| ≤ 2*g.N := by
    simp only [pass,neg_neg,abs_mul,abs_of_pos hr']
    exact (mul_le_of_le_one_right hr'.le (abs_sin_le_one _)).trans hr.2
  have hy : |(pass r (p,θ)).im| ≤ 5*g.N := by
    simp only [pass,abs_le]
    constructor <;> linarith only [mul_le_of_le_one_right hr'.le (cos_le_one θ),
      mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hr'.le,hr.2,hp.1,hp.2,h.scale,h.depth_le]
  refine ⟨⟨⟨?_,(h.pass_top hr hθ le_rfl).mpr hp.2⟩,mt (h.pass_top hr hθ h.depth_pos.le).mp
    hp.1.not_gt⟩,?_⟩
  · obtain ⟨hx',hx''⟩ := abs_le.mp hx
    obtain ⟨hy',hy''⟩ := abs_le.mp hy
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
      linarith only [hx',hx'',hy',hy'',h.scale,h.far_end,h.order_end,hr.2,show g.H = 10*g.L from rfl]
  · exact ⟨by linarith only [(abs_le.mp hx).1,h.scale,h.far_end,h.order_end],
      by linarith only [(abs_le.mp hx).2,h.scale,h.far_end]⟩

end Valid
end Column
end UniqueCFT.Entropy.Sweep.Inner.Far
end
