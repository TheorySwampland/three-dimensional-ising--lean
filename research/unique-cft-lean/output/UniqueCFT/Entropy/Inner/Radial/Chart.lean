module

public import UniqueCFT.Entropy.Inner.Radial.Weight
public import UniqueCFT.Geometry.Polygon.Radial
public import UniqueCFT.Entropy.Inner.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Moving the arc at fixed inradius. Its support in the direction
of the old normal decreases strictly at every interior angle, which
determines the radius before the angle. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open Real Set Geometry Geometry.Polygon

def radialChart (n : ℕ) (q : ℝ) (p : ℝ × ℝ) : ℂ :=
  radialVertex n q p.1 + capPoint p.1 0 p.2

theorem radialChart_eq (n : ℕ) (q r θ : ℝ) :
    radialChart n q (r,θ) = radialVertex n q r + asComplex (r • normal θ) := by
  simp only [radialChart, asComplex, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    normal, capPoint, zero_add]

theorem continuous_radialChart (n : ℕ) (q : ℝ) : Continuous (radialChart n q) := by
  have he : radialChart n q = fun p : ℝ × ℝ => asComplex
      (((q - p.1) * tan (turn n / 2)) + p.1 * sin p.2, (q - p.1) + p.1 * cos p.2) := by
    funext p
    simp only [radialChart, radialVertex, capPoint, zero_add, asComplex]
    rfl
  rw [he]
  exact continuous_asComplex.comp (((continuous_const.sub continuous_fst).mul continuous_const |>.add
    (continuous_fst.mul (continuous_sin.comp continuous_snd))).prodMk ((continuous_const.sub continuous_fst).add
      (continuous_fst.mul (continuous_cos.comp continuous_snd))))

variable {n : ℕ} {θ φ s t r : ℝ}

theorem radialWeight_pos (hn : 2 ≤ n) (hθ : θ ∈ Ioo 0 (turn n)) :
    0 < radialWeight n θ := by
  obtain ⟨ht,hu⟩ := turn_half hn
  have hc := cos_pos_of_mem_Ioo (x := turn n / 2)
    ⟨by linarith only [ht,pi_pos], by linarith only [hu,pi_pos]⟩
  have ha : |θ - turn n / 2| < turn n / 2 :=
    abs_lt.mpr ⟨by linarith only [hθ.1], by linarith only [hθ.2]⟩
  have hh := strictAntiOn_cos
    (show |θ - turn n / 2| ∈ Icc 0 π from
      ⟨abs_nonneg _, by linarith only [ha,hu,pi_pos]⟩)
    (show turn n / 2 ∈ Icc 0 π from
      ⟨(half_pos ht).le, by linarith only [hu,pi_pos]⟩) ha
  rw [cos_abs, ← radialWeight_cos hn] at hh
  exact pos_of_mul_pos_left (by linarith only [hh] :
    0 < radialWeight n θ * cos (turn n / 2)) hc.le

theorem radialChart_radius_le (hn : 2 ≤ n) (hs : 0 < s) (hθ : θ ∈ Ioo 0 (turn n))
    (q : ℝ) (he : radialChart n q (r,θ) = radialChart n q (s,φ)) : s ≤ r := by
  have hx := congrArg Complex.re he
  have hy := congrArg Complex.im he
  simp only [radialChart, radialVertex, capPoint, Complex.add_re, Complex.add_im, zero_add] at hx hy
  apply le_of_mul_le_mul_right _ (radialWeight_pos hn hθ)
  rw [radialWeight]
  have hc := mul_le_mul_of_nonneg_left (cos_le_one (φ - θ)) hs.le
  rw [cos_sub] at hc
  linarith only [hc, congrArg (fun x => x * sin θ) hx, congrArg (fun x => x * cos θ) hy,
    congrArg (fun x => r * x) (sin_sq_add_cos_sq θ)]

theorem radialChart_injOn (hn : 2 ≤ n) (q : ℝ) (hs : 0 < s) :
    InjOn (radialChart n q) (Ioc s t ×ˢ Ioo 0 (turn n)) := by
  rintro ⟨r,θ⟩ ⟨hr,hθ⟩ ⟨a,φ⟩ ⟨ha,hφ⟩ he
  have hr' : 0 < r := hs.trans hr.1
  have ha' : 0 < a := hs.trans ha.1
  obtain rfl := le_antisymm (radialChart_radius_le hn hr' hφ q he.symm)
    (radialChart_radius_le hn ha' hθ q he)
  have hc := congrArg Complex.im he
  simp only [radialChart, radialVertex, capPoint, Complex.add_im, add_right_inj,
    mul_right_inj' hr'.ne'] at hc
  have hu := (turn_half hn).2.trans (half_le_self pi_pos.le)
  exact Prod.ext rfl (strictAntiOn_cos.injOn ⟨hθ.1.le, hθ.2.le.trans hu⟩
    ⟨hφ.1.le, hφ.2.le.trans hu⟩ hc)

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
