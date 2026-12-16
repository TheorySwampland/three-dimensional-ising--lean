module

public import UniqueCFT.Geometry.Kelvin.Curvature
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Sign of a transverse cut in the inverted tangent frame. The
linear term is computed by reflection. Both the normal coordinate
of the boundary and the inversion remainder are quadratic. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Filter
open scoped Topology ComplexConjugate

variable {B : Set ℂ} {p n a e : ℂ}

theorem ConvexAt.frontier_bound (h : ConvexAt B p n) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ z in 𝓝 p, z ∈ frontier B →
      |dot n (z-p)| ≤ K*‖z-p‖^2 := by
  obtain ⟨k,K,hk,hK,hb⟩ := h.bounds
  have hf : Continuous (fun z => dot n (z-p)) := by unfold dot; fun_prop
  have hg : Continuous (fun z => -K*‖z-p‖^2) := by fun_prop
  refine ⟨K,hk.trans_le hK,?_⟩
  filter_upwards [eventually_eventually_nhds.mpr hb] with z hz
  intro he
  refine abs_le.mpr ⟨?_,?_⟩
  · rw [← neg_mul]
    apply le_of_not_gt
    intro ht
    apply he.2
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hz,(isOpen_lt hf hg).mem_nhds ht] with w hw ht
    exact hw.1 ht
  have hu : dot n (z-p) ≤ 0 := by
    apply le_of_not_gt
    intro ht
    obtain ⟨w,hw,hw',hu⟩ := ((mem_closure_iff_frequently.mp he.1).and_eventually
      (hz.and ((isOpen_lt continuous_const hf).mem_nhds ht))).exists
    exact (hw'.2 hw).not_ge (le_trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hk.le) (sq_nonneg _)) hu.le)
  exact hu.trans (mul_nonneg (hk.trans_le hK).le (sq_nonneg _))

theorem dot_I_mul (e z : ℂ) : dot (Complex.I * e) z = (conj e * z).im := by
  rw [dot,map_mul,mul_assoc,Complex.conj_I,neg_mul,Complex.neg_re,Complex.I_mul_re,neg_neg]

theorem dot_rot (θ : Circle) (n z : ℂ) :
    dot n z = dot (rotation θ n) (rotation θ z) := by
  have h : conj (θ:ℂ) * θ = 1 := by
    rw [Complex.conj_mul',Circle.norm_coe,Complex.ofReal_one,one_pow]
  rw [dot,dot,rotation_apply,rotation_apply,map_mul,
    show conj (θ:ℂ) * conj n * ((θ:ℂ)*z) = conj (θ:ℂ) * θ * (conj n * z) by ring,h,one_mul]

theorem dot_reflected (ha : a ≠ 0) (n e : ℂ) :
    dot (reflected a n) (reflected a e) = dot n e := by
  have ha' : conj a ≠ 0 := by simpa using ha
  have hh : conj (reflected a n) * reflected a e = n * conj e := by
    simp only [reflected,map_neg,map_mul,map_div₀,Complex.conj_conj]
    field_simp
  rw [dot,hh,← Complex.conj_re (n*conj e),map_mul,Complex.conj_conj]
  rfl

theorem tangent_component (ha : a ≠ 0) (hn : ‖n‖ = 1) (e : ℂ) :
    (rotation (straight (reflected a n) (reflected_unit ha hn))
      (reflected a (Complex.I*e))).re = dot n e := by
  have hu : reflected a (Complex.I*e) = -Complex.I * reflected a e := by
    rw [reflected,reflected,map_mul,Complex.conj_I]
    ring
  rw [hu]
  change (Complex.I * conj (reflected a n) * (-Complex.I * reflected a e)).re = _
  rw [show Complex.I * conj (reflected a n) * (-Complex.I * reflected a e) =
    -(Complex.I^2) * (conj (reflected a n)*reflected a e) by ring,Complex.I_sq,neg_neg,one_mul]
  exact dot_reflected ha _ _

private theorem sign_estimate {r x y b K L u v : ℝ} (hr : 0 < r)
    (hb : 0 < b) (hb' : b ≤ 1) (hu : u ≤ -b) (hv : |v| ≤ 1)
    (hy : |y| ≤ K*r^2) (hd : r ≤ |x|+|y|) (hs : 2*(K+|L|)*r < b) :
    let T := u*x+v*y-L*r^2
    (0 < T ↔ x < 0) ∧ (T < 0 ↔ 0 < x) := by
  have he := mul_lt_mul_of_pos_right hs hr
  have hl : 0 ≤ |L| * r^2 := mul_nonneg (abs_nonneg _) (sq_nonneg _)
  have h₁ : r/2 < |x| := by
    linarith only [he,hl,hy,hd,mul_le_mul_of_nonneg_right hb' hr.le]
  have h₂ : |v*y-L*r^2| < b*|x| := by
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (sq_nonneg r)]
    linarith only [he,hy,mul_lt_mul_of_pos_left h₁ hb,
      mul_le_mul_of_nonneg_right hv (abs_nonneg y)]
  dsimp only
  rcases lt_trichotomy x 0 with hx|hx|hx
  · rw [abs_of_neg hx] at h₂
    have ht : 0 < u*x+v*y-L*r^2 := by
      linarith only [(abs_lt.mp h₂).1,mul_le_mul_of_nonpos_right hu hx.le]
    exact ⟨iff_of_true ht hx,iff_of_false ht.not_gt hx.not_gt⟩
  · rw [hx,abs_zero] at h₁
    linarith only [h₁,hr]
  rw [abs_of_pos hx] at h₂
  have ht : u*x+v*y-L*r^2 < 0 := by
    linarith only [(abs_lt.mp h₂).2,mul_le_mul_of_nonneg_right hu hx.le]
  exact ⟨iff_of_false ht.not_gt hx.not_gt,iff_of_true ht hx⟩

theorem ConvexAt.inverted_sign {c : ℂ} {b : ℝ}
    (h : ConvexAt B (inv (p-c)) (reflected (p-c) n))
    (ha : p-c ≠ 0) (hn : ‖n‖ = 1) (he : ‖e‖ = 1)
    (hb : 0 < b) (hb' : b ≤ 1) (ht : b ≤ dot n (-e)) :
    let θ := straight (reflected (p-c) n) h.unit
    ∀ᶠ z in 𝓝 (inv (p-c)), z ∈ frontier B →
      (0 < (conj e * (c+inv z-p)).im ↔ (rotation θ (z-inv (p-c))).re < 0) ∧
      ((conj e * (c+inv z-p)).im < 0 ↔ 0 < (rotation θ (z-inv (p-c))).re) := by
  let a := p-c
  let m := reflected a (Complex.I*e)
  let R := rotation (straight (reflected a n) h.unit)
  let L := dot (Complex.I*e) a
  have hi : inv a ≠ 0 := fun h => ha (involutive.injective (h.trans inv_zero.symm))
  have hv : |(R m).im| ≤ 1 := by
    refine (Complex.abs_im_le_norm _).trans ?_
    rw [R.norm_map]
    exact (reflected_unit ha (show ‖Complex.I*e‖ = 1 by rw [norm_mul,Complex.norm_I,he,one_mul])).le
  have hu : (R m).re ≤ -b := by
    have hd : dot n (-e) = -dot n e := by rw [dot,dot,mul_neg,Complex.neg_re]
    rw [hd] at ht
    exact (tangent_component ha hn e).trans_le (by linarith only [ht])
  obtain ⟨K,_,hk⟩ := h.frontier_bound
  have hs : ∀ᶠ z in 𝓝 (inv a), 2*(K+|L|)*‖z-inv a‖ < b := by
    apply (isOpen_lt (by fun_prop : Continuous (fun z : ℂ => 2*(K+|L|)*‖z-inv a‖))
      continuous_const).mem_nhds
    simpa using hb
  dsimp only
  filter_upwards [hk,hs,eventually_ne_nhds hi] with z hz hs hz'
  intro hm
  by_cases h₀ : z = inv a
  · rw [h₀,inv_inv,show c+a-p = 0 by unfold a; abel]
    simp [a]
  have hy : |(R (z-inv a)).im| ≤ K*‖z-inv a‖^2 := by
    rw [show (R (z-inv a)).im = _ from straight_im h.unit _]
    exact hz hm
  have hd : ‖z-inv a‖ ≤ |(R (z-inv a)).re| + |(R (z-inv a)).im| :=
    (R.norm_map _).symm.le.trans (Complex.norm_le_abs_re_add_abs_im _)
  have ht' := sign_estimate (norm_pos_iff.mpr (sub_ne_zero.mpr h₀)) hb hb' hu hv hy hd hs
  have hi' : inv z ≠ 0 := fun h => hz' (involutive.injective (h.trans inv_zero.symm))
  have hq := inversion_dot ha hi' (Complex.I*e)
  rw [inv_inv,dot_I_mul,← show c + inv z - p = inv z - (p-c) by abel,
    dot_rot (straight (reflected a n) h.unit) (reflected (p-c) (Complex.I*e))] at hq
  have hh (x y : ℂ) : dot x y = x.re*y.re+x.im*y.im := by
    rw [dot,Complex.mul_re,Complex.conj_re,Complex.conj_im,neg_mul,sub_neg_eq_add]
  rw [hh] at hq
  have hr (x : ℝ) : x * ‖inv z‖^2 < 0 ↔ x < 0 := by
    simpa using (mul_lt_mul_iff_left₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi')) :
      x * ‖inv z‖^2 < 0 * ‖inv z‖^2 ↔ x < 0)
  rw [hq,mul_pos_iff_of_pos_right (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hi')),hr]
  exact ht'

end UniqueCFT.Geometry.Kelvin
end
