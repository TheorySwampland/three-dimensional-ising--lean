module

public import UniqueCFT.Entropy.Inner.Polygon.Label
public import UniqueCFT.Geometry.Polygon.Thickness
public import UniqueCFT.Geometry.Polygon.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform control of the polygon entropy all the way to a vanishing
side length. The additive increase of the disk absorbs the change of
the polygon core even at the common disk endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided

open UniqueCFT.Geometry.Polygon
open scoped Pointwise

variable {S : Finset Site → ℝ} {A B W : Set ℂ} {n : ℕ} {a b M r s q R : ℝ}

theorem average_bound (hb : SiteBound S M) (ha : 0 < a) (hr : a ≤ r)
    (hR : r ≤ R) (he : R ≤ b) (hA : Window A) (hB : Window B)
    (hW : Window W) (hw : A ⊆ W) (hm : A ⊆ B) (hd : B ⊆ (R/r) • A) :
    dist (average S A) (average S B) ≤ (2*b/a^2 * volume.real W * M) * (R-r) := by
  have hp := ha.trans_le hr
  have ht := average_dilate_bound hb (div_pos (hp.trans_le hR) hp).le hA hB hm hd
  have hv := measureReal_mono (μ := volume) hw hW.bounded.measure_lt_top.ne
  have hu := mul_le_mul (factor_bound ha hr hR he) hv measureReal_nonneg
    (mul_nonneg (sub_nonneg.mpr hR)
      (div_nonneg (mul_nonneg zero_le_two (hp.le.trans (hR.trans he))) (sq_nonneg _)))
  rw [dist_comm,Real.dist_eq]
  refine ht.trans (le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right hu
    ((abs_nonneg _).trans (hb 0 ∅))).trans_eq ?_)) <;> ring

/-- Radius change needed to cover both polygon cores. -/
def radialFactor (n : ℕ) := 1 + ‖centerMap n‖ * (2 * tan (turn n / 2))

theorem radialFactor_ge (hn : 2 ≤ n) : 1 ≤ radialFactor n :=
  le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) (mul_nonneg zero_le_two
    ((half_pos (turn_half hn).1).le.trans (tan_bounds hn).1)))

theorem side_antitone (hn : 2 ≤ n) (q : ℝ) : Antitone (side n q) :=
  fun _ _ h => mul_le_mul_of_nonneg_left (sub_le_sub_left h q)
    (mul_nonneg zero_le_two ((half_pos (turn_half hn).1).le.trans (tan_bounds hn).1))

/-- A uniform radial entropy constant on a compact interval of
positive rounding radii at fixed inradius q. -/
def radialBound (n : ℕ) (q a M : ℝ) :=
  2 * (2*((1 + radialFactor n)*q)/a^2 *
    volume.real (rounded n (side n q 0) q) * M) * radialFactor n

theorem radial_dist (hb : SiteBound S M) (hn : 2 ≤ n) (ha : 0 < a)
    (hr : a ≤ r) (hrs : r ≤ s) (hs : s ≤ q) :
    dist (average S (rounded n (side n q r) r)) (average S (rounded n (side n q s) s)) ≤
      radialBound n q a M * (s-r) := by
  let R := r + radialFactor n * (s-r)
  have hp := ha.trans_le hr
  have hK := radialFactor_ge hn
  have hR : s ≤ R := by
    unfold R
    linarith only [le_mul_of_one_le_left (sub_nonneg.mpr hrs) hK]
  have hu : R ≤ (1+radialFactor n)*q := by
    have he := mul_le_mul_of_nonneg_left ((sub_le_self s hp.le).trans hs) (zero_le_one.trans hK)
    unfold R
    linarith only [he,hrs,hs]
  have he : s + ‖centerMap n‖ * (side n q r - side n q s) = R := by
    unfold R side radialFactor
    ring
  have hl := side_nonneg hn hs
  have hm := side_antitone hn q hrs
  have hw := (rounded_mono hm n r).trans ((rounded_mono (side_antitone hn q hp.le) n r).trans
    (rounded_radius_mono (hrs.trans hs) _ _))
  have hd := radius_dilate hl hp (hrs.trans hR) n
  have h₁ := average_bound hb ha hr (hrs.trans hR) hu (window_rounded _ _ _)
    (window_rounded _ _ _) (window_rounded _ _ _) hw (rounded_mono hm n r)
    ((rounded_radius_mono hrs _ _).trans ((rounded_thicken hl hm n s).trans (by rw [he]; exact hd)))
  have h₂ := average_bound hb ha hr (hrs.trans hR) hu (window_rounded _ _ _)
    (window_rounded _ _ _) (window_rounded _ _ _) hw (rounded_radius_mono hrs _ _)
    ((rounded_radius_mono hR _ _).trans hd)
  refine (dist_triangle _ (average S (rounded n (side n q s) r)) _).trans ?_
  rw [dist_comm] at h₁
  refine (add_le_add h₁ h₂).trans_eq ?_
  unfold R radialBound
  ring


theorem radial_ac (hb : SiteBound S M) (hn : 2 ≤ n) (hq : 0 < q)
    (ha : a ≤ log q) :
    AbsolutelyContinuousOnInterval (fun x => polygonCost S n q (exp x)) a (log q) := by
  have hp := exp_pos a
  have hK := zero_le_one.trans (radialFactor_ge hn)
  have hM := (abs_nonneg _).trans (hb 0 ∅)
  have hpos : 0 ≤ radialBound n q (exp a) M := by
    unfold radialBound
    have h := measureReal_nonneg (μ := volume) (s := rounded n (side n q 0) q)
    positivity
  have he : LipschitzOnWith ⟨_,hpos⟩
      (fun r => average S (rounded n (side n q r) r)) (Icc (exp a) q) := by
    have h (r : ℝ) (hr : r ∈ Icc (exp a) q) (s : ℝ) (hs : s ∈ Icc (exp a) q) (hrs : r ≤ s) :
        dist (average S (rounded n (side n q r) r)) (average S (rounded n (side n q s) s)) ≤
          radialBound n q (exp a) M * dist r s := by
      rw [dist_comm r s,Real.dist_eq s r,abs_of_nonneg (sub_nonneg.mpr hrs)]
      exact radial_dist hb hn hp hr.1 hrs hs.2
    apply LipschitzOnWith.of_dist_le_mul
    intro r hr s hs
    rcases le_total r s with hrs | hrs
    · exact h r hr s hs hrs
    · rw [dist_comm,dist_comm r s]
      exact h s hs r hr hrs
  have hm : MapsTo exp (uIcc a (log q)) (Icc (exp a) q) := by
    rw [uIcc_of_le ha]
    exact fun _ hx => ⟨exp_le_exp.mpr hx.1,(exp_le_exp.mpr hx.2).trans_eq (exp_log hq)⟩
  have hf := he.comp_absolutelyContinuousOnInterval hm
    (contDiff_exp.contDiffOn.absolutelyContinuousOnInterval)
  refine hf.fun_sub ?_
  apply ContDiffOn.absolutelyContinuousOnInterval
  unfold side
  fun_prop

theorem cost_disk (S : Finset Site → ℝ) (hn : 0 < n) (q : ℝ) :
    polygonCost S n q q = diskCost S q - π*q * stripCeiling S := by
  have he : rounded n 0 q = ball 0 q := by
    ext z
    simp only [mem_rounded_iff hn,zero_smul,mem_ball]
    exact ⟨fun h => by obtain ⟨_,_,_,hz⟩ := h; exact hz,
      fun hz => ⟨le_rfl,0,core_zero hn zero_le_one,hz⟩⟩
  rw [polygonCost,side,sub_self,mul_zero,mul_zero,zero_add,he,diskCost]


end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
