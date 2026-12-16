module

public import UniqueCFT.Entropy.Loop.Turn.Range
public import UniqueCFT.Entropy.Loop.Turn.Vertex
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The vertical velocities of a shrinking rotating arc and its terminal
tangent agree at the contact, since the distant endpoint is fixed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Turn

open Set Real

variable {R δ t x φ : ℝ}

def phase (s t x : ℝ) := arcsin ((x+s*sin t)/s) - t

def vel (R t x : ℝ) : ℝ :=
  if x ≤ joinX (radius R t) t (incline t) then
    let φ := phase (radius R t) t x
    (radius R t * sin φ - deriv (radius R) t * (1 - cos φ)) / cos (t+φ)
  else (64*R-x)/cos (t+incline t)^2

theorem measurable_vel (R : ℝ) : Measurable (Function.uncurry (vel R)) := by
  have hm : Measurable (radius R) := by unfold radius coeff incline; fun_prop
  have hd := measurable_deriv (radius R)
  unfold Function.uncurry vel
  apply Measurable.ite
  · apply measurableSet_le measurable_snd
    unfold joinX incline
    fun_prop
  · dsimp only
    unfold phase
    fun_prop
  · unfold incline
    fun_prop

theorem Range.deriv_nonpos (h : Range R δ) (ht : t ∈ Icc 0 δ) :
    deriv (radius R) t ≤ 0 := by
  obtain ⟨_,hd,hn⟩ := h.direction t ht
  exact hd.deriv.trans_le hn

theorem Range.cos_bound (h : Range R δ) (ht : t ∈ Icc 0 δ) (hφ : φ ∈ Icc 0 (incline t)) :
    1/2 ≤ cos (t+φ) :=
  Fillet.cos_lower ⟨add_nonneg ht.1 hφ.1,by linarith only [hφ.2,(h.angle ht).2.2.2]⟩

theorem Range.arc_contact (h : Range R δ) (ht : t ∈ Icc 0 δ) (hx : 0 < x)
    (hu : x ≤ joinX (radius R t) t (incline t)) :
    ∃ φ ∈ Ioc 0 (incline t), x = joinX (radius R t) t φ := by
  obtain ⟨φ,hφ,he,_⟩ := join_contact (h.angle ht) hx.le hu
  refine ⟨φ,⟨lt_of_le_of_ne hφ.1 ?_,hφ.2⟩,he⟩
  rintro rfl
  simp [joinX] at he
  exact hx.ne' he

theorem vel_arc (h : Range R δ) (ht : t ∈ Icc 0 δ) (hφ : φ ∈ Ioc 0 (incline t)) :
    vel R t (joinX (radius R t) t φ) =
      (radius R t*sin φ - deriv (radius R) t*(1-cos φ))/cos (t+φ) := by
  have ha := h.angle ht
  have hl := (neg_nonpos.mpr pi_div_two_pos.le).trans (add_nonneg ht.1 hφ.1.le)
  have hu : t+incline t ≤ π/2 := by linarith only [ha.2.2.2,two_le_pi]
  have hm := add_le_add_right hφ.2 t
  have hp : joinX (radius R t) t φ ≤ joinX (radius R t) t (incline t) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right
      (sin_le_sin_of_le_of_le_pi_div_two hl hu hm) _) ha.1.le
  have he : phase (radius R t) t (joinX (radius R t) t φ) = φ := by
    rw [phase,joinX,mul_sub,sub_add_cancel,mul_div_cancel_left₀ _ ha.1.ne',
      arcsin_sin hl (hm.trans hu),add_sub_cancel_left]
  rw [vel,ite_eq_left hp]
  simp only [he]

private theorem seam (h : Range R δ) (ht : t ∈ Icc 0 δ) :
    (radius R t*sin (incline t) - deriv (radius R) t*(1-cos (incline t))) /
      cos (t+incline t) =
    (64*R-joinX (radius R t) t (incline t))/cos (t+incline t)^2 := by
  have hd := denom_pos (incline_range (h.times ht))
  have ha := h.angle ht
  have hc := ha.cos_add (right_mem_Icc.mpr ha.beta.1.le)
  have hs : radius R t * (1-cos (incline t)) =
      R * (64*sin (t+incline t) - endpoint*cos (t+incline t)) := by
    rw [radius,coeff,mul_assoc,div_mul_cancel₀ _ hd.ne']
  have hv : deriv (radius R) t * (1-cos (incline t)) =
      R * (-(64*cos (t+incline t)) - endpoint*sin (t+incline t)) +
      radius R t * (2*sin (incline t)) := by
    rw [show deriv (radius R) t = _ from ((coeff_derivative (h.times ht)).const_mul R).deriv,
      mul_assoc,div_mul_cancel₀ _ hd.ne', radius]
    ring
  have he := sin_sub (t+incline t) (incline t)
  rw [add_sub_cancel_right] at he
  rw [hv,joinX]
  field_simp
  linarith only [congrArg (fun y => y*sin (t+incline t)) hs,
    congrArg (fun y => radius R t*y) he,
    congrArg (fun y => R*y) (sin_sq_add_cos_sq (t+incline t))]

theorem vel_line (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hx : joinX (radius R t) t (incline t) ≤ x) :
    vel R t x = (64*R-x)/cos (t+incline t)^2 := by
  rcases hx.eq_or_lt with rfl|hh
  · rw [vel_arc h ht (right_mem_Ioc.mpr (h.angle ht).beta.1)]
    exact seam h ht
  rw [vel,ite_eq_right hh.not_ge]

theorem vel_arc_lower (h : Range R δ) (ht : t ∈ Icc 0 δ) (hφ : φ ∈ Ioc 0 (incline t)) :
    radius R t*sin φ ≤ cos (t+φ)*vel R t (joinX (radius R t) t φ) := by
  have hc := (h.angle ht).cos_add (Ioc_subset_Icc_self hφ)
  rw [vel_arc h ht hφ,mul_div_cancel₀ _ hc.ne']
  linarith only [mul_nonpos_of_nonpos_of_nonneg (h.deriv_nonpos ht)
    (sub_nonneg.mpr (cos_le_one φ))]

theorem vel_line_lower (h : Range R δ) (ht : t ∈ Icc 0 δ)
    (hx : joinX (radius R t) t (incline t) ≤ x) (hx' : x ≤ 32*R) :
    R ≤ vel R t x := by
  have ha := h.angle ht
  have hc := ha.cos_add (right_mem_Icc.mpr ha.beta.1.le)
  rw [vel_line h ht hx,le_div_iff₀ (sq_pos_of_pos hc)]
  have hh := mul_le_of_le_one_right h.positive.le (cos_sq_le_one (t+incline t))
  linarith only [hh,hx',h.positive]

theorem vel_pos (h : Range R δ) (ht : t ∈ Icc 0 δ) (hx : x ∈ Ioo 0 (64*R)) :
    0 < vel R t x := by
  have ha := h.angle ht
  rcases le_total x (joinX (radius R t) t (incline t)) with hu|hu
  · obtain ⟨φ,hφ,he⟩ := h.arc_contact ht hx.1 hu
    rw [he]
    have hp := sin_pos_of_mem_Ioo (show φ ∈ Ioo 0 π from ⟨hφ.1,hφ.2.trans_lt ha.beta.2⟩)
    exact pos_of_mul_pos_right ((mul_pos ha.1 hp).trans_le (vel_arc_lower h ht hφ))
      (ha.cos_add (Ioc_subset_Icc_self hφ)).le
  rw [vel_line h ht hu]
  exact div_pos (sub_pos.mpr hx.2) (sq_pos_of_pos (ha.cos_add (right_mem_Icc.mpr ha.beta.1.le)))

end UniqueCFT.Entropy.Sweep.Shoulder.Turn
end
