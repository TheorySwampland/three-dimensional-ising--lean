module

public import UniqueCFT.Entropy.Loop.Fillet.Boundary
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Three changes of variable for the rounded shoulder. The height
increases along the arc, while the two horizontal parametrizations
run from right to left. The tangency belongs to the circular piece. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory

def arcX (s u β φ : ℝ) := s*sin (β-φ) - (s+u)*sin β

def tailX (s u β y : ℝ) := -(s+u)*sin β - (y-rise s β)/sin β

variable {s u β : ℝ}

private theorem jacobian {A B : Set ℝ} {f d : ℝ → ℝ}
    (hm : MeasurableSet A) (hd : ∀ x ∈ A, HasDerivAt f (d x) x)
    (hi : InjOn f A) (he : f '' A = B)
    (F H : ℝ → ℝ) (hp : ∀ x ∈ A, |d x| * F (f x) = H x) :
    (IntegrableOn F B ↔ IntegrableOn H A) ∧
    (∫ x in B, F x) = ∫ y in A, H y := by
  have hd' : ∀ x ∈ A, HasDerivWithinAt f (d x) A x :=
    fun x hx => (hd x hx).hasDerivWithinAt
  have ht : EqOn (fun x => |d x| • F (f x)) H A := fun x hx => hp x hx
  rw [← he,integrableOn_image_iff_integrableOn_abs_deriv_smul hm hd' hi,
    integral_image_eq_integral_abs_deriv_smul hm hd' hi, integrableOn_congr_fun ht hm,
    setIntegral_congr_fun hm ht]
  exact ⟨Iff.rfl,rfl⟩

theorem rise_integral (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ)) (j : ℝ → ℝ) :
    (IntegrableOn j (Ioc 0 (rise s β)) ↔
      IntegrableOn (fun φ => s*sin φ*j (rise s φ)) (Ioc 0 β)) ∧
    (∫ y in Ioc 0 (rise s β), j y) = ∫ φ in Ioc 0 β, s*sin φ*j (rise s φ) := by
  have hm : StrictMonoOn (rise s) (Icc 0 β) := by
    intro x hx y hy hxy
    have hi : Icc (0:ℝ) β ⊆ Icc 0 π := Icc_subset_Icc_right (axis_angle_pi hb).le
    exact mul_lt_mul_of_pos_left (sub_lt_sub_left
      (Real.strictAntiOn_cos (hi hx) (hi hy) hxy) _) hs
  have hc : Continuous (rise s) := by unfold rise; fun_prop
  refine jacobian measurableSet_Ioc (f := rise s) (d := fun φ => s * sin φ)
    (fun φ _ => rise_deriv s φ) (hm.injOn.mono Ioc_subset_Icc_self) ?_ _ _ ?_
  · rw [hc.continuousOn.image_Ioc_of_strictMonoOn hb.1.le hm]
    simp [rise]
  intro φ hφ
  rw [abs_of_nonneg (mul_nonneg hs.le (angle_sin ⟨hφ.1.le,hφ.2.trans hb.2⟩))]

theorem arc_integral (hs : 0 < s) (hb : β ∈ Ioc 0 (1/2:ℝ))
    (F H : ℝ → ℝ) (hp : ∀ φ ∈ Ioc 0 β, s*cos (β-φ) * F (arcX s u β φ) = H φ) :
    (IntegrableOn F (Ico (-(s+u)*sin β) (-(u*sin β))) ↔ IntegrableOn H (Ioc 0 β)) ∧
    (∫ x in Ico (-(s+u)*sin β) (-(u*sin β)), F x) = ∫ φ in Ioc 0 β, H φ := by
  have ht (x : ℝ) (hx : x ∈ Icc 0 β) : β - x ∈ Icc (-(π/2)) (π/2) :=
    ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans (sub_nonneg.mpr hx.2),
      (sub_le_self _ hx.1).trans (axis_angle_small hb).le⟩
  have hm : StrictAntiOn (arcX s u β) (Icc 0 β) := fun x hx y hy hxy =>
    sub_lt_sub_right (mul_lt_mul_of_pos_left
      (strictMonoOn_sin (ht y hy) (ht x hx) (sub_lt_sub_left hxy _)) hs) _
  have hc : Continuous (arcX s u β) := by unfold arcX; fun_prop
  refine jacobian measurableSet_Ioc (f := arcX s u β) (d := fun φ => -(s * cos (β-φ)))
    ?_ (hm.injOn.mono Ioc_subset_Icc_self) ?_ F H ?_
  · intro φ _
    simpa only [arcX,neg_mul,mul_neg,mul_one,neg_one_mul] using!
      ((((hasDerivAt_id' φ).const_sub β).sin.const_mul s).sub_const ((s+u)*sin β))
  · rw [hc.continuousOn.image_Ioc_of_strictAntiOn hb.1.le hm]
    simp only [arcX,sub_self,sin_zero,mul_zero,zero_sub,sub_zero]
    congr 1 <;> ring
  intro φ hφ
  have hh : β - φ ∈ Icc 0 (1/2:ℝ) :=
    ⟨sub_nonneg.mpr hφ.2,(sub_le_self _ hφ.1.le).trans hb.2⟩
  have hcos := (by norm_num : (0:ℝ) < 1/2).trans_le (cos_lower hh)
  rw [abs_neg,abs_of_pos (mul_pos hs hcos)]
  exact hp φ hφ

theorem tail_integral (hb : β ∈ Ioc 0 (1/2:ℝ)) (F H : ℝ → ℝ)
    (hp : ∀ y ∈ Ioi (rise s β), (sin β)⁻¹ * F (tailX s u β y) = H y) :
    (IntegrableOn F (Iio (-(s+u)*sin β)) ↔ IntegrableOn H (Ioi (rise s β))) ∧
    (∫ x in Iio (-(s+u)*sin β), F x) = ∫ y in Ioi (rise s β), H y := by
  have h := axis_angle_sin hb
  have hm : StrictAnti (tailX s u β) := fun x y hxy =>
    sub_lt_sub_left (div_lt_div_of_pos_right (sub_lt_sub_right hxy _) h) _
  refine jacobian measurableSet_Ioi (f := tailX s u β) (d := fun _ => -(sin β)⁻¹)
    ?_ hm.injective.injOn ?_ F H ?_
  · intro y _
    simpa only [tailX,one_div] using!
      ((((hasDerivAt_id' y).sub_const (rise s β)).div_const (sin β)).const_sub (-(s+u)*sin β))
  · ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact sub_lt_self _ (div_pos (sub_pos.mpr hy) h)
    intro hx
    refine ⟨(-(s+u)*sin β-x)*sin β + rise s β,
      lt_add_of_pos_left _ (mul_pos (sub_pos.mpr hx) h),?_⟩
    rw [tailX,add_sub_cancel_right,mul_div_cancel_right₀ _ h.ne',sub_sub_cancel]
  intro y hy
  rw [abs_neg,abs_of_pos (inv_pos.mpr h)]
  exact hp y hy

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
