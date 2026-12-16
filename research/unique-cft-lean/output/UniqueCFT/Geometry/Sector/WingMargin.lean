module

public import UniqueCFT.Geometry.Sector.WingDevelop
public import UniqueCFT.Geometry.Sector.Prior
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
The angular inequality in the projected disk is singular at the negative
tip. Multiplication by the depth gives a continuous signed margin there,
since outside a bounded set of angles the roof is quadratic.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector.Wing

open Wedge RayCut Pulse Set Filter
open scoped Topology

variable {R : ℝ} {F : Profile} {v : ℝ × ℝ} {p : Point}

def correction (F : Profile) (y : ℝ) := 1 + y^2 - F y

private theorem correction_bound (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F) :
    ∃ B : ℝ, ∀ y, 0 ≤ correction F y ∧ correction F y ≤ B := by
  obtain ⟨δ,M,_,hM⟩ := ht
  refine ⟨M^2,fun y => ⟨sub_nonneg.mpr (by simpa [parabola] using hF.upper y),?_⟩⟩
  rcases le_total M |y| with h|h
  · have he := hM y (Or.inr (by simpa using h))
    simpa [correction, he, parabola] using sq_nonneg M
  have hy : y^2 ≤ M^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold correction
  linarith only [hy,hF.lower y]

private theorem continuous_correction (R : ℝ) (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F) :
    Continuous (fun v : ℝ × ℝ => (R+v.2)^2 * correction F (-v.1/(R+v.2))) := by
  rw [continuous_iff_continuousAt]
  intro v
  by_cases hv : R + v.2 = 0
  · obtain ⟨B,hB⟩ := correction_bound hF ht
    have hc : Continuous (fun v : ℝ × ℝ => (R+v.2)^2 * B) := by fun_prop
    rw [ContinuousAt]
    simp only [hv, zero_pow (by decide : 2 ≠ 0), zero_mul]
    have hb : Tendsto (fun v : ℝ × ℝ => (R+v.2)^2 * B) (𝓝 v) (𝓝 0) := by
      simpa only [hv, zero_pow (by decide : 2 ≠ 0), zero_mul] using hc.tendsto v
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb
      (fun w => mul_nonneg (sq_nonneg _) (hB _).1)
      (fun w => mul_le_mul_of_nonneg_left (hB _).2 (sq_nonneg _))
  have hc := hF.continuous
  unfold Profile at F
  unfold correction
  fun_prop

def margin (R : ℝ) (F : Profile) (v : ℝ × ℝ) : ℝ :=
  (R+v.2) * (R-v.2) - v.1^2 + (R+v.2)^2 * correction F (-v.1/(R+v.2))

theorem continuous_margin (R : ℝ) (hF : Fits 1 1 0 F) (ht : Trimmed 1 1 0 F) :
    Continuous (margin R F) :=
  Continuous.add (by fun_prop) (continuous_correction R hF ht)

theorem margin_eq (F : Profile) (hv : R + v.2 ≠ 0) :
    margin R F v = (R+v.2) * (2*R - (R+v.2) * F (-v.1/(R+v.2))) := by
  unfold margin correction
  field_simp
  ring

private theorem positive_depth (hR : 0 < R) (hF : Fits 1 1 0 F)
    (hm : 0 ≤ margin R F v) (hv : R + v.2 ≠ 0) : 0 < R + v.2 := by
  rw [margin_eq F hv] at hm
  by_contra! hn
  exact (mul_neg_of_neg_of_pos (hn.lt_of_ne hv) (sub_pos.mpr
    ((mul_nonpos_of_nonpos_of_nonneg hn (zero_le_one.trans (hF.lower _))).trans_lt
      (mul_pos two_pos hR)))).not_ge hm

theorem margin_pos (hR : 0 < R) (hF : Fits 1 1 0 F) :
    0 < margin R F p.2 ↔ p ∈ domain R F := by
  constructor
  · intro hm
    have hv : R + p.2.2 ≠ 0 := by
      intro he
      simp only [margin, he, zero_mul, zero_sub, zero_pow (by decide : 2 ≠ 0),
        add_zero] at hm
      exact (neg_nonpos.mpr (sq_nonneg _)).not_gt hm
    have hs := positive_depth hR hF hm.le hv
    rw [margin_eq F hv] at hm
    have ht := sub_pos.mp (pos_of_mul_pos_right hm hs.le)
    have hu := (le_mul_of_one_le_right hs.le (hF.lower _)).trans_lt ht
    exact ⟨abs_lt.mpr ⟨by linarith only [hs], by linarith only [hu]⟩, ht⟩
  intro hp
  have hs : 0 < R + p.2.2 := by linarith only [(abs_lt.mp hp.1).1]
  rw [margin_eq F hs.ne']
  exact mul_pos hs (sub_pos.mpr hp.2)

def reach (R : ℝ) (F : Profile) (y : ℝ) := 2*R / F y

theorem margin_zero (hR : 0 < R) (hF : Fits 1 1 0 F) (hm : margin R F v = 0) :
    v = (0,-R) ∨ ∃ y : ℝ, v = (-(reach R F y * y),reach R F y - R) := by
  by_cases he : R + v.2 = 0
  · simp only [margin, he, zero_mul, zero_sub, zero_pow (by decide : 2 ≠ 0),
      add_zero, neg_eq_zero, sq_eq_zero_iff] at hm
    exact Or.inl (Prod.ext hm (by dsimp only; linarith))
  have hs := positive_depth hR hF hm.ge he
  rw [margin_eq F he, mul_eq_zero, or_iff_right he, sub_eq_zero] at hm
  let y := -v.1/(R+v.2)
  have hy : reach R F y = R + v.2 :=
    (div_eq_iff (one_pos.trans_le (hF.lower y)).ne').mpr hm
  right
  refine ⟨y, ?_⟩
  rw [hy]
  simp only [y, mul_div_cancel₀ _ hs.ne', neg_neg, add_sub_cancel_left]

theorem domain_of_cone (hR : 0 < R) (hF : Fits 1 1 0 F)
    (hp : turn R p ∈ cone ((2*R)⁻¹ • F)) : p ∈ domain R F := by
  have hd : 0 < R + p.2.2 := by simpa [depth, turn, add_comm] using cone_depth hp
  have h := cone_price_lt hp ((turn R p).2.1 / depth 0 (turn R p))
  simp only [price, Pi.smul_apply, smul_eq_mul, sub_self, zero_pow (by decide : 2 ≠ 0),
    zero_div, add_zero, turn, depth, zero_sub, neg_sub, sub_neg_eq_add, add_comm p.2.2 R] at h
  have ha : 0 < 2*R := mul_pos two_pos hR
  rw [inv_mul_eq_div, ← one_div, div_lt_div_iff₀ ha hd] at h
  rw [one_mul,mul_comm] at h
  have hu := (le_mul_of_one_le_right hd.le (hF.lower _)).trans_lt h
  exact ⟨abs_lt.mpr ⟨by linarith only [hd],by linarith only [hu]⟩, h⟩

end UniqueCFT.Geometry.Sector.Wing
end
