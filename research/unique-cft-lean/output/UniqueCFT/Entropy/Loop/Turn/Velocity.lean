module

public import UniqueCFT.Entropy.Loop.Turn.VelocityLaw
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! At the junction the two height functions have the same value and
the same derivative. Their slopes therefore converge even when the active
branch depends on the time of observation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real Filter
open scoped Topology

variable {R δ t x φ s β : ℝ}

private theorem arc_root (hs : 0 < s) (hc : 0 < cos (t+φ)) :
    √(s^2 - (joinX s t φ + s*sin t)^2) = s*cos (t+φ) := by
  have hv : s^2 - (joinX s t φ + s*sin t)^2 = (s*cos (t+φ))^2 := by
    rw [joinX,mul_sub,sub_add_cancel,mul_pow,mul_pow]
    linarith only [congrArg (fun a => s^2*a) (sin_sq_add_cos_sq (t+φ))]
  rw [hv,sqrt_sq (mul_pos hs hc).le]

private theorem line_join (h : AtAngle s t β) :
    arc s t (joinX s t β) = line s t β (joinX s t β) := by
  have hc := h.cos_add (right_mem_Icc.mpr h.beta.1.le)
  have hj := component_join s t β β
  rw [sub_self,cos_zero,mul_one,component_eq] at hj
  rw [arc,arc_root h.1 hc,line,eq_div_iff hc.ne']
  linarith only [hj]

private theorem arc_calc (hs : 0 < s) (hc : 0 < cos (t+φ)) (ds : ℝ) :
    ds*cos t + s*(-sin t*1) -
      (2*s*ds - 2*(s*sin (t+φ))*(ds*sin t+s*(cos t*1))) / (2*(s*cos (t+φ))) =
    (s*sin φ - ds*(1-cos φ))/cos (t+φ) := by
  have he := sin_sub (t+φ) t
  have hf := cos_sub (t+φ) t
  rw [add_sub_cancel_left] at he hf
  rw [he,hf]
  field_simp
  ring

private theorem arc_derivative (h : Range R δ) (ht : t ∈ Icc 0 δ) (hx : 0 < x)
    (hu : x ≤ joinX (radius R t) t (incline t)) :
    HasDerivAt (fun u => arc (radius R u) u x) (vel R t x) t := by
  obtain ⟨φ,hφ,he⟩ := h.arc_contact ht hx hu
  have hs := (h.angle ht).1
  have hc := (h.angle ht).cos_add (Ioc_subset_Icc_self hφ)
  have hv : √(radius R t ^ 2 - (x + radius R t*sin t)^2) = radius R t*cos (t+φ) := by
    rw [he,arc_root hs hc]
  have hn : radius R t ^ 2 - (x + radius R t*sin t)^2 ≠ 0 := by
    intro hz
    rw [hz,sqrt_zero] at hv
    exact (mul_pos hs hc).ne hv
  obtain ⟨_,hd,_⟩ := h.direction t ht
  have hr := hd.differentiableAt.hasDerivAt
  have hi := hasDerivAt_id' t
  have ha := ((hr.fun_pow 2).sub (((hr.mul hi.sin).const_add x).fun_pow 2)).sqrt hn
  apply ((hr.mul hi.cos).sub ha).congr_deriv
  simp only [Pi.sub_apply,Pi.mul_apply,Nat.cast_ofNat,Nat.reduceSub,pow_one]
  rw [hv,he,vel_arc h ht hφ,joinX,mul_sub,sub_add_cancel]
  exact arc_calc hs hc (deriv (radius R) t)

private theorem line_derivative (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hu : joinX (radius R t) t (incline t) ≤ x) :
    HasDerivAt (fun u => line (radius R u) u (incline u) x) (vel R t x) t := by
  have ha := h.angle ht
  have hc := ha.cos_add (right_mem_Icc.mpr ha.beta.1.le)
  have hd : HasDerivAt incline (-2) t := by
    exact (((hasDerivAt_id' t).const_mul 2).const_sub (1/4)).congr_deriv (by ring)
  have hh : HasDerivAt (fun u => u + incline u) (-1) t :=
    ((hasDerivAt_id' t).add hd).congr_deriv (by norm_num)
  have hh' := (Real.hasDerivAt_tan hc.ne').comp t hh
  change HasDerivAt (fun u => tan (u + incline u)) (1/cos (t+incline t)^2 * (-1)) t at hh'
  have hk : HasDerivAt (fun u => (x-64*R)*tan (u+incline u) + R*endpoint) (vel R t x) t := by
    rw [vel_line h ht hu]
    apply ((hh'.const_mul (x-64*R)).add_const _).congr_deriv
    ring
  apply hk.congr_of_eventuallyEq
  have hb := denom_pos (incline_range (h.times ht))
  filter_upwards [hh.cos.continuousAt.eventually (lt_mem_nhds hc),
    (hd.cos.const_sub 1).continuousAt.eventually (lt_mem_nhds hb)] with u h₁ h₂
  change 0 < cos (u + incline u) at h₁
  change 0 < 1 - cos (incline u) at h₂
  rw [line,radius,coeff,mul_assoc R,div_mul_cancel₀ _ h₂.ne',tan_eq_sin_div_cos]
  field_simp
  ring

theorem roof_derivative (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hx : x ∈ Ioo 0 (64*R)) :
    HasDerivAt (fun u => roof R u x) (vel R t x) t := by
  let j := fun u => joinX (radius R u) u (incline u)
  have hj : ContinuousAt j t := by
    obtain ⟨_,hd,_⟩ := h.direction t ht
    have hp := hd.continuousAt
    unfold j joinX incline
    fun_prop
  rcases lt_trichotomy x (j t) with hu|hu|hu
  · apply (arc_derivative h ht hx.1 hu.le).congr_of_eventuallyEq
    filter_upwards [hj.eventually (lt_mem_nhds hu)] with u hp
    exact ite_eq_left (le_of_lt (show x < j u from hp))
  · have ha := arc_derivative h ht hx.1 hu.le
    have hl := line_derivative h ht hu.ge
    have he : arc (radius R t) t x = line (radius R t) t (incline t) x :=
      hu.symm ▸ line_join (h.angle ht)
    rw [hasDerivAt_iff_tendsto_slope]
    intro W hW
    have hva := (hasDerivAt_iff_tendsto_slope.mp ha).eventually (eventually_mem_set.mpr hW)
    have hvl := (hasDerivAt_iff_tendsto_slope.mp hl).eventually (eventually_mem_set.mpr hW)
    change ∀ᶠ u in 𝓝[≠] t, slope (fun v => roof R v x) t u ∈ W
    filter_upwards [hva,hvl] with u hu₁ hu₂
    rw [slope_def_field] at hu₁ hu₂ ⊢
    dsimp only [roof,graph]
    rw [ite_eq_left (show x ≤ joinX (radius R t) t (incline t) from hu.le)]
    split
    · exact hu₁
    · rw [he]
      exact hu₂
  apply (line_derivative h ht hu.le).congr_of_eventuallyEq
  filter_upwards [hj.eventually (gt_mem_nhds hu)] with u hp
  exact ite_eq_right (show j u < x from hp).not_ge

private theorem radius_bound (h : Range R δ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 δ, -deriv (radius R) t ≤ B := by
  let v := fun t => R * ((-(64*cos (t+incline t)) - endpoint*sin (t+incline t) +
    coeff t * (2*sin (incline t))) / (1-cos (incline t)))
  have hc : ContinuousOn v (Icc 0 δ) := by
    intro t ht
    have hd := coeff_continuous (h.times ht)
    have hn := (denom_pos (incline_range (h.times ht))).ne'
    have hi : Continuous incline := by unfold incline; fun_prop
    apply ContinuousAt.continuousWithinAt
    unfold v
    exact continuousAt_const.mul (ContinuousAt.div (by fun_prop) (by fun_prop) hn)
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 0,le_max_right _ _,fun t ht => ?_⟩
  have he : deriv (radius R) t = v t := ((coeff_derivative (h.times ht)).const_mul R).deriv
  rw [he]
  exact (neg_le_abs _).trans ((show |v t| ≤ B by simpa only [Real.norm_eq_abs] using hB t ht).trans
    (le_max_left _ _))

theorem vel_bound (h : Range R δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 δ, ∀ x ∈ Ioo 0 (64*R), vel R t x ≤ C := by
  obtain ⟨B,hB,hb⟩ := radius_bound h
  let C := 256 * R + 4 * B
  have hp : 0 ≤ C := by unfold C; linarith only [h.positive,hB]
  refine ⟨C,hp,fun t ht x hx => ?_⟩
  have ha := h.angle ht
  rcases le_total x (joinX (radius R t) t (incline t)) with hu|hu
  · obtain ⟨φ,hφ,he⟩ := h.arc_contact ht hx.1 hu
    have hc := ha.cos_add (Ioc_subset_Icc_self hφ)
    rw [he,vel_arc h ht hφ,div_le_iff₀ hc]
    have h₁ := (mul_le_of_le_one_right ha.1.le (sin_le_one φ)).trans (h.scale t ht).2
    have h₂ := mul_le_mul (hb t ht) (show 1-cos φ ≤ 2 by linarith only [neg_one_le_cos φ])
      (sub_nonneg.mpr (cos_le_one φ)) hB
    have h₃ := mul_le_mul_of_nonneg_left (h.cos_bound ht (Ioc_subset_Icc_self hφ)) hp
    unfold C at *
    linarith only [h₁,h₂,h₃,h.positive]
  have hφ := right_mem_Icc.mpr ha.beta.1.le
  have hc := ha.cos_add hφ
  rw [vel_line h ht hu, div_le_iff₀ (sq_pos_of_pos hc)]
  have hl := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) (h.cos_bound ht hφ) 2) hp
  unfold C at *
  linarith only [hl,hB,hx.1]

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
