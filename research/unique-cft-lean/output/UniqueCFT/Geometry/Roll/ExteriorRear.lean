module

public import UniqueCFT.Geometry.Roll.ExteriorMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Uniform bounds on the rear sweep. Only a contact point on the
unit circle needs an orientation test for the inward inclusion.
On the shorter arc the same orientation holds on the entire sweep
after the active disk has been removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll

open Set Real Metric

variable {d θ ψ x : ℝ} {z : ℂ}

theorem center_sq (d θ : ℝ) : ‖center d θ‖^2 = 2*d*(center d θ).im := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [center]
  linarith only [congrArg (fun a => d^2*a) (sin_sq_add_cos_sq θ)]

theorem center_bound (hd : 0 ≤ d) (θ : ℝ) : ‖center d θ‖ ≤ 2*d := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity),center_sq,sq (2*d)]
  exact mul_le_mul_of_nonneg_left (show d*(1-cos θ) ≤ 2*d by
    linarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos θ) hd]) (by positivity)

theorem dist_center_sq (z : ℂ) (d θ : ℝ) :
    dist z (center d θ)^2 = ‖z‖^2 + 2*d*(z.re*sin θ+(d-z.im)*(1-cos θ)) := by
  rw [dist_eq_norm,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,center]
  linarith only [congrArg (fun a => d^2*a) (sin_sq_add_cos_sq θ)]

theorem rear_witness (hz : z ∈ closure (rear d ψ)) :
    ∃ θ ∈ Icc 0 ψ, dist z (center d θ) ≤ 1 := by
  let I := Icc 0 ψ
  let A := {u : ℂ × I | dist u.1 (center d u.2) ≤ 1}
  have hs : IsClosed A :=
    isClosed_le (continuous_fst.dist ((continuous_center d).comp
      (continuous_subtypeVal.comp continuous_snd))) continuous_const
  have hi : rear d ψ ⊆ Prod.fst '' A := by
    rintro y ⟨⟨θ,hθ,hy⟩,_⟩
    exact ⟨(y,⟨θ,hθ⟩),hy.le,rfl⟩
  have : CompactSpace I := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨⟨_,θ⟩,ht,rfl⟩ := closure_minimal hi (isClosedMap_fst_of_compactSpace _ hs) hz
  exact ⟨θ,θ.property,ht⟩

theorem rear_bound (hd : d ∈ Icc (3/2) 3) (hz : z ∈ closure (rear d ψ)) : ‖z‖ ≤ 7 := by
  obtain ⟨θ,_,ht⟩ := rear_witness hz
  have hb := center_bound (by linarith only [hd.1] : 0 ≤ d) θ
  have he := dist_triangle z (center d θ) 0
  rw [dist_zero_right,dist_zero_right] at he
  linarith only [ht,hb,hd.2,he]

theorem compact_rear (hd : d ∈ Icc (3/2) 3) (ψ : ℝ) : IsCompact (closure (rear d ψ)) :=
  (isCompact_closedBall 0 7).of_isClosed_subset isClosed_closure fun _ hz =>
    mem_closedBall_zero_iff.mpr (rear_bound hd hz)

theorem rear_external (hz : z ∈ closure (rear d ψ)) : 1 ≤ ‖z‖ := by
  refine closure_minimal (s := rear d ψ) ?_
    (show IsClosed {y : ℂ | 1 ≤ ‖y‖} from isClosed_le continuous_const continuous_norm) hz
  exact fun _ hy => le_of_not_ge fun he => hy.2 (mem_closedBall_zero_iff.mpr he)

theorem rear_orientation (hd : 0 < d) (hp : ψ ≤ π) (hz : z ∈ closure (rear d ψ)) :
    z.re ≤ 0 ∨ d ≤ z.im := by
  refine closure_minimal (s := rear d ψ) ?_ (show IsClosed {y : ℂ | y.re ≤ 0 ∨ d ≤ y.im} from
    (isClosed_le Complex.continuous_re continuous_const).union
      (isClosed_le continuous_const Complex.continuous_im)) hz
  rintro y ⟨⟨θ,hθ,hy⟩,he⟩
  have hn : 1 < ‖y‖ := lt_of_not_ge fun hh => he (mem_closedBall_zero_iff.mpr hh)
  apply or_iff_not_imp_left.mpr
  intro hx
  by_contra! hu
  have h₁ := mul_nonneg (le_of_not_ge hx)
    (sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hp))
  have h₂ := mul_nonneg (sub_nonneg.mpr hu.le) (sub_nonneg.mpr (cos_le_one θ))
  have hs := pow_lt_pow_left₀ hy dist_nonneg (show 2 ≠ 0 by decide)
  rw [dist_center_sq] at hs
  linarith only [hs,pow_lt_pow_left₀ hn zero_le_one (show 2 ≠ 0 by decide),
    mul_nonneg (mul_pos two_pos hd).le (add_nonneg h₁ h₂)]

theorem rear_left (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hz : z ∈ closure (rear d ψ)) : z.re ≤ 0 := by
  have hd' : 0 < d := by linarith only [hd.1]
  have hp' : ψ ≤ π := by linarith only [hp,pi_pos]
  by_contra! hx
  have hy := (rear_orientation hd' hp' hz).resolve_left hx.not_ge
  obtain ⟨θ,hθ,ht⟩ := rear_witness hz
  rw [dist_eq_norm] at ht
  have ha := (Complex.abs_re_le_norm _).trans ht
  have hb := (Complex.abs_im_le_norm _).trans ht
  simp only [Complex.sub_re,Complex.sub_im,center] at ha hb
  have hs := sin_nonneg_of_nonneg_of_le_pi hθ.1 (hθ.2.trans hp')
  have hs' : sin θ ≤ 2/3 := by
    linarith only [(abs_le.mp ha).2,hx,mul_le_mul_of_nonneg_right hd.1 hs]
  have hc : -(2/3) ≤ cos θ := by
    have hh := cos_le_cos_of_nonneg_of_le_pi hθ.1
      (show 2*π/3 ≤ π by linarith only [pi_pos]) (hθ.2.trans hp)
    rw [show 2*π/3 = π-π/3 by ring,cos_pi_sub,cos_pi_div_three] at hh
    linarith only [hh]
  have hc' : cos θ ≤ 2/3 := by
    rcases le_total 0 (cos θ) with hu|hu
    · linarith only [mul_le_mul_of_nonneg_right hd.1 hu,(abs_le.mp hb).2,hy]
    linarith only [hu]
  have h₁ := pow_le_pow_left₀ hs hs' 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨hc,hc'⟩) 2
  rw [sq_abs] at h₂
  linarith only [h₁,h₂,sin_sq_add_cos_sq θ]

theorem rear_den (hd : d ∈ Icc (3/2) 3) (hx : x ∈ Ioo 0 (1/8))
    (hz : z ∈ closure (rear d ψ)) : (1+(-x:ℝ)*z : ℂ) ≠ 0 := by
  apply g_den
  rw [abs_neg,abs_of_pos hx.1]
  exact (mul_le_mul_of_nonneg_left (rear_bound hd hz) hx.1.le).trans_lt
    (by linarith only [hx.2])

theorem shift_left (hx : x ∈ Ioo 0 (1/8)) (hl : z.re ≤ 0)
    (h : (1+(-x:ℝ)*z : ℂ) ≠ 0) : (g (-x) z).re ≤ -x := by
  apply le_of_mul_le_mul_right _ (den_pos h)
  rw [g_re h,den_formula]
  have hu := unit_gap (show |x| < 1 by rw [abs_of_pos hx.1]; linarith only [hx.2])
  linarith only [mul_nonpos_of_nonneg_of_nonpos hu.le
    (sub_nonpos.mpr (hl.trans (mul_nonneg hx.1.le (sq_nonneg ‖z‖))))]

theorem rear_shift (hd : d ∈ Icc (3/2) 3) (hp : ψ ≤ 2*π/3)
    (hx : x ∈ Ioo 0 (1/8)) (hz : z ∈ closure (rear d ψ)) : (g (-x) z).re ≤ -x :=
  shift_left hx (rear_left hd hp hz) (rear_den hd hx hz)

end UniqueCFT.Geometry.Roll
end
