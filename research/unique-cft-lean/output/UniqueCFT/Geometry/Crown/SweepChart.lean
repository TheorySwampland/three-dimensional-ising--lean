module

public import UniqueCFT.Geometry.Crown.SweepScale
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-! Coordinates of the patch swept out on the right circular arc. The
moving center is exactly one radius from the fixed tangency. This
makes the entrance time a rational function of the physical point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real

variable (g : Layout)

def chart (p : ℝ × ℝ) : ℝ × ℝ :=
  (g.X + p.1 * (sin p.2 - g.s), p.1 * (cos p.2 - g.c))

def tip (r θ : ℝ) := Complex.measurableEquivRealProd.symm (g.chart (r,θ))

def speed (θ : ℝ) := 1 - (g.s*sin θ + g.c*cos θ)

def atRadius (z : ℂ) :=
  ((z.re-g.X)^2 + z.im^2) / (-(2*g.above true z))

def area (n : ℕ) (b e : ℝ) :=
  (fun p : ℝ × ℝ => g.tip p.1 p.2) '' (Ioo b e ×ˢ Ioo 0 (cut n))

theorem continuous_chart : Continuous g.chart := by unfold chart; fun_prop

theorem continuous_tip : Continuous (fun p : ℝ × ℝ => g.tip p.1 p.2) :=
  Complex.equivRealProdCLM.symm.continuous.comp g.continuous_chart

theorem measurable_atRadius : Measurable g.atRadius := by
  unfold atRadius above offset
  simp only [axis, ↓reduceIte]
  fun_prop

theorem tip_re (r θ : ℝ) : (g.tip r θ).re = g.X + r * (sin θ - g.s) := rfl

theorem tip_im (r θ : ℝ) : (g.tip r θ).im = r * (cos θ - g.c) := rfl

theorem tip_above (r θ : ℝ) : g.above true (g.tip r θ) = -(r * g.speed θ) := by
  rw [above,offset,tip_re,tip_im,speed]
  change g.s * (g.X + r * (sin θ - g.s) - g.X) + _ = _
  linear_combination -r * g.unit

variable {g} {r θ : ℝ}

theorem tip_atRadius (hr : 0 < r) (hθ : 0 < g.speed θ) :
    g.atRadius (g.tip r θ) = r := by
  rw [atRadius,tip_above,div_eq_iff (neg_ne_zero.mpr (mul_ne_zero two_ne_zero (neg_ne_zero.mpr (mul_pos hr hθ).ne'))),
    tip_re,tip_im,speed]
  linear_combination r^2 * g.unit + r^2 * sin_sq_add_cos_sq θ

variable {n : ℕ} {N b e : ℝ}

theorem cut_lt (hn : 256 ≤ n) (hθ : θ ∈ Ioo 0 (cut n)) : θ < angle n := by
  rw [cut_angle] at hθ
  exact hθ.2.trans (half_lt_self (angle_bounds hn).1)

theorem cut_small (hn : 256 ≤ n) (hθ : θ ∈ Ioo 0 (cut n)) :
    θ ∈ Icc (-(π/2)) (π/2) :=
  ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans hθ.1.le,
    (cut_lt hn hθ).le.trans (angle_bounds hn).2.1⟩

theorem Track.speed_lower (h : g.Track n N b e) (hθ : θ ∈ Ioo 0 (cut n)) :
    1 ≤ 8*(n:ℝ)^2 * g.speed θ := by
  have hn := (by norm_num : (0:ℝ) < 256).trans_le (cast_large h.large)
  have hp := sub_pos.mpr (cut_lt h.large hθ)
  have ha : |angle n - θ| ≤ π := by
    rw [abs_of_pos hp]
    linarith only [hθ.1,(angle_bounds h.large).2.1,pi_pos]
  have hl : cut n ≤ angle n - θ := by
    rw [cut_angle] at hθ ⊢
    linarith only [hθ.2]
  have ht : 2 / π ^ 2 * (cut n)^2 ≤ 1 - cos (angle n - θ) := by
    have he := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hθ.1.le.trans hθ.2.le) hl 2) (by positivity : (0:ℝ) ≤ 2/π^2)
    linarith only [he,cos_le_one_sub_mul_cos_sq ha]
  rw [speed,h.sine,h.cosine,add_comm (sin _ * _),← cos_sub]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ 8*(n:ℝ)^2))
  exact le_of_eq (by unfold cut; field_simp; ring)

theorem Track.speed_pos (h : g.Track n N b e) (hθ : θ ∈ Ioo 0 (cut n)) : 0 < g.speed θ :=
  pos_of_mul_pos_right (zero_lt_one.trans_le (h.speed_lower hθ)) (by positivity)

theorem Track.tip_inj (h : g.Track n N b e) :
    InjOn (fun p : ℝ × ℝ => g.tip p.1 p.2) (Ioo b e ×ˢ Ioo 0 (cut n)) := by
  rintro ⟨r,θ⟩ ⟨hr,hθ⟩ ⟨t,φ⟩ ⟨ht,hφ⟩ htip
  dsimp only at hr hθ ht hφ
  have hr' := h.pos (Ioo_subset_Icc_self hr)
  have ht' := h.pos (Ioo_subset_Icc_self ht)
  change g.tip r θ = g.tip t φ at htip
  have he := congrArg g.atRadius htip
  rw [tip_atRadius hr' (h.speed_pos hθ),tip_atRadius ht' (h.speed_pos hφ)] at he
  subst t
  have hx := congrArg Complex.re htip
  rw [tip_re,tip_re] at hx
  have hs := sub_left_inj.mp (mul_left_cancel₀ hr'.ne' (add_left_cancel hx))
  exact Prod.ext rfl (strictMonoOn_sin.injOn (cut_small h.large hθ) (cut_small h.large hφ) hs)

theorem Track.chart_inj (h : g.Track n N b e) :
    InjOn g.chart (Ioo b e ×ˢ Ioo 0 (cut n)) := by
  intro p hp q hq he
  exact h.tip_inj hp hq (congrArg Complex.measurableEquivRealProd.symm he)

theorem Track.area_measurable (h : g.Track n N b e) : MeasurableSet (g.area n b e) :=
  (measurableSet_Ioo.prod measurableSet_Ioo).image_of_continuousOn_injOn
    g.continuous_tip.continuousOn h.tip_inj

end UniqueCFT.Geometry.Crown.Layout
end
