module

public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A finite analytic iteration for a scalar output calibration.
Different initial gains are allowed. Their effect decays at a
polynomial times geometric rate, leaving only the discrepancy of
the two response functions on the common interval. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Calibrate

open Set Filter
open scoped Topology

def update (C q m : ℝ) (f : ℝ → ℝ) (t : ℝ) := t - m/(2*C)*(f t-q)

def iterate (C q m : ℝ) (f : ℝ → ℝ) : ℕ → ℝ
  | 0 => m
  | k+1 => update C q m f (iterate C q m f k)

structure Valid (c C r q m : ℝ) (f : ℝ → ℝ) : Prop where
  start : m ∈ Icc (1-r) (1+r)
  center : |f 1 - q| ≤ c*r
  slope : ∀ x ∈ Icc (1-r) (1+r), ∀ y ∈ Icc (1-r) (1+r), x ≤ y →
    c*(y-x) ≤ f y - f x ∧ f y - f x ≤ C*(y-x)

def rate (c C : ℝ) := 1-c/(4*C)

variable {c C r q m m' x y ε K d : ℝ} {f g : ℝ → ℝ}

theorem rate_bounds (hc : 0 < c) (hC : c ≤ C) : rate c C ∈ Ico (1/2:ℝ) 1 := by
  have h := hc.trans_le hC
  unfold rate
  constructor
  · have he : c/(4*C) ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith only [hc,hC])
    linarith only [he]
  exact sub_lt_self _ (by positivity)

namespace Valid

variable (h : Valid c C r q m f) (hc : 0 < c) (hC : c ≤ C) (hr : r ∈ Ioc 0 (1/2))
include h hr

theorem bounds : m ∈ Icc (1/2:ℝ) 2 :=
  ⟨by linarith only [h.start.1,hr.2],by linarith only [h.start.2,hr.2]⟩

include hc hC

theorem interval (hx : x ∈ Icc (1-r) (1+r)) (hy : y ∈ Icc (1-r) (1+r)) (he : x ≤ y) :
    update C q m f y - update C q m f x ∈ Icc 0 (rate c C * (y-x)) := by
  obtain ⟨hm,hm'⟩ := h.bounds hr
  have hp := hc.trans_le hC
  have hmp : 0 < m := by linarith only [hm]
  obtain ⟨hl,hu⟩ := h.slope _ hx _ hy he
  have hz := mul_nonneg hc.le (sub_nonneg.mpr he)
  have ha := mul_le_mul hm hl hz (by positivity : 0 ≤ m)
  have hb := mul_le_mul hm' hu (hz.trans hl) zero_le_two
  rw [mem_Icc,update,update,rate]
  constructor <;> field_simp <;> linarith only [ha,hb]

theorem contraction (hx : x ∈ Icc (1-r) (1+r)) (hy : y ∈ Icc (1-r) (1+r)) :
    |update C q m f y - update C q m f x| ≤ rate c C * |y-x| := by
  rcases le_total x y with he|he
  · have ht := h.interval hc hC hr hx hy he
    rw [abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr he)]
    exact ht.2
  · have ht := h.interval hc hC hr hy hx he
    rw [abs_sub_comm,abs_sub_comm y x,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr he)]
    exact ht.2

theorem stable (k : ℕ) : iterate C q m f k ∈ Icc (1-r) (1+r) := by
  induction k with
  | zero => exact h.start
  | succ k ih =>
    have hm := h.bounds hr
    have hp := hc.trans_le hC
    have hz : 0 ≤ m/(2*C) := div_nonneg (by linarith only [hm.1]) (by positivity)
    have hi : 1 ∈ Icc (1-r) (1+r) :=
      ⟨sub_le_self _ hr.1.le,le_add_of_nonneg_right hr.1.le⟩
    have hl := left_mem_Icc.mpr (hi.1.trans hi.2)
    have hu := right_mem_Icc.mpr (hi.1.trans hi.2)
    have ha : f (1-r)-q ≤ 0 := by
      linarith only [(abs_le.mp h.center).2,(h.slope _ hl _ hi hi.1).1]
    have hb : 0 ≤ f (1+r)-q := by
      linarith only [(abs_le.mp h.center).1,(h.slope _ hi _ hu hi.2).1]
    rw [iterate]
    refine ⟨le_trans ?_ (sub_nonneg.mp (h.interval hc hC hr hl ih ih.1).1),
      le_trans (sub_nonneg.mp (h.interval hc hC hr ih hu ih.2).1) ?_⟩
    · exact le_sub_iff_add_le.mpr (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hz ha))
    exact sub_le_self _ (mul_nonneg hz hb)

theorem movement (k : ℕ) :
    |iterate C q m f (k+1) - iterate C q m f k| ≤ rate c C ^ k := by
  induction k with
  | zero =>
    have hx := h.stable hc hC hr 1
    have hy := h.stable hc hC hr 0
    rw [pow_zero,abs_le]
    constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2,hr.2]
  | succ k ih =>
    rw [pow_succ']
    exact (h.contraction hc hC hr (h.stable hc hC hr k) (h.stable hc hC hr (k+1))).trans
      (mul_le_mul_of_nonneg_left ih ((by norm_num : (0:ℝ) ≤ 1/2).trans (rate_bounds hc hC).1))

theorem compare (h' : Valid c C r q m' g)
    (hm : |m-m'| ≤ K*d) (hf : ∀ x ∈ Icc (1-r) (1+r), |f x-g x| ≤ ε*d) (k : ℕ) :
    |update C q m f (iterate C q m' g k) - iterate C q m' g (k+1)| ≤
      1/C * (ε*d) + 2*(K*d) * rate c C ^ k := by
  have hp := hc.trans_le hC
  have hm₁ := h.bounds hr
  have hm₂ := h'.bounds hr
  have hp' : 0 < m' := by linarith only [hm₂.1]
  have ha : 0 ≤ m/(2*C) := div_nonneg (by linarith only [hm₁.1]) (by positivity)
  have hb : m/(2*C) ≤ 1/C := by field_simp; linarith only [hm₁.2]
  have hq : |(m-m')/m'| ≤ 2*(K*d) := by
    rw [abs_div,abs_of_pos hp',div_le_iff₀ hp']
    exact hm.trans (by nlinarith only [hm₂.1,(abs_nonneg _).trans hm])
  have hy := h'.stable hc hC hr k
  have hv := h'.movement hc hC hr k
  let y := iterate C q m' g k
  have he : update C q m f y - iterate C q m' g (k+1) =
      m/(2*C)*(g y-f y) + ((m-m')/m')*(iterate C q m' g (k+1)-y) := by
    rw [iterate,update,update]
    change y - m / (2*C) * (f y-q) - (y - m' / (2*C) * (g y-q)) = _
    dsimp [y]
    field_simp
    ring
  refine le_trans (le_of_eq (congrArg abs he)) ((abs_add_le _ _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_sub_comm (g y) (f y)]
  exact add_le_add (mul_le_mul hb (hf y hy) (abs_nonneg _) (by positivity))
    (mul_le_mul hq hv (abs_nonneg _) ((abs_nonneg _).trans hq))

end Valid

theorem error_bound (hc : 0 < c) (hC : c ≤ C) (hr : r ∈ Ioc 0 (1/2))
    (hε : 0 < ε) (h : Valid c C r q m f) (h' : Valid c C r q m' g) (hd : 0 ≤ d)
    (hm : |m-m'| ≤ K*d) (hf : ∀ x ∈ Icc (1-r) (1+r), |f x-g x| ≤ ε*d) (k : ℕ) :
    |iterate C q m f k - iterate C q m' g k| ≤
      (4/c)*ε*d + K*d*(1+4*(k:ℝ))*rate c C^k := by
  have hp := hc.trans_le hC
  have hR := rate_bounds hc hC
  have hn : 0 ≤ rate c C := (by norm_num : (0:ℝ) ≤ 1/2).trans hR.1
  induction k with
  | zero =>
    simpa only [iterate,Nat.cast_zero,mul_zero,add_zero,mul_one,pow_zero] using
      hm.trans (le_add_of_nonneg_left (show 0 ≤ (4/c)*ε*d by positivity))
  | succ k ih =>
    have ha := (h.contraction hc hC hr (h'.stable hc hC hr k) (h.stable hc hC hr k)).trans
      (mul_le_mul_of_nonneg_left ih hn)
    have hb := h.compare hc hC hr h' hm hf k
    have he : rate c C * ((4 / c) * ε * d) + 1 / C * (ε * d) = (4 / c) * ε * d := by
      unfold rate
      field_simp
      ring
    have hl := mul_le_mul_of_nonneg_right hR.1
      (mul_nonneg ((abs_nonneg _).trans hm) (pow_nonneg hn k))
    refine le_trans (abs_sub_le _ _ _) ((add_le_add ha hb).trans ?_)
    rw [Nat.cast_succ,pow_succ]
    linarith only [he,hl]

theorem exists_iterations (hc : 0 < c) (hC : c ≤ C) (hr : r ∈ Ioc 0 (1/2))
    (hε : 0 < ε) (_hK : 0 ≤ K) :
    ∃ k : ℕ, ∀ {q m m' : ℝ} {f g : ℝ → ℝ} {d : ℝ},
      Valid c C r q m f → Valid c C r q m' g → 0 ≤ d → |m-m'| ≤ K*d →
      (∀ x ∈ Icc (1-r) (1+r), |f x-g x| ≤ ε*d) →
      |iterate C q m f k - iterate C q m' g k| ≤ (1+4/c)*ε*d := by
  have hR := rate_bounds hc hC
  have hn : 0 ≤ rate c C := (by norm_num : (0:ℝ) ≤ 1/2).trans hR.1
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hn hR.2
  have hs := tendsto_self_mul_const_pow_of_lt_one hn hR.2
  have hL : Tendsto (fun k : ℕ => K*(1+4*(k:ℝ))*rate c C^k) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero,mul_assoc,mul_add,add_mul,mul_one] using
      (ht.add (hs.const_mul 4)).const_mul K
  obtain ⟨k,hk⟩ := (hL.eventually_le_const hε).exists
  refine ⟨k,?_⟩
  intro q m m' f g d h h' hd hm hf
  refine (error_bound hc hC hr hε h h' hd hm hf k).trans ?_
  have hk' := mul_le_mul_of_nonneg_right hk hd
  linarith only [hk']

theorem iterate_div (C q m : ℝ) (f : ℝ → ℝ) (k : ℕ) {z : ℝ} (hz : z ≠ 0) :
    iterate C q m f k / z = iterate C q (m/z) (fun θ => f (θ*z)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterate,iterate,update,update,← ih,div_mul_cancel₀ _ hz]
    ring

end UniqueCFT.Rigidity.Calibrate
end
