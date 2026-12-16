module

public import UniqueCFT.Entropy.Pulse.RailProfile
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Differentiability in the actual transverse coordinates. The linear
bend term cancels when the height is tested against its tangent.
Consequently the derivative formula holds even at a step junction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse.Speed

open Asymptotics Filter Geometry.Pulse PulseWord
open scoped Topology

variable {R h τ k u : ℝ} (s : Speed R h τ k)

theorem inverse_le (w : Path) (hu : |u| ≤ R) (x y : ℝ) :
    |(s.position w hu).symm y - (s.position w hu).symm x| ≤
      |y-x| / (1-R*|k|) := by
  obtain ⟨a,rfl⟩ := (s.position w hu).surjective x
  obtain ⟨b,rfl⟩ := (s.position w hu).surjective y
  rw [OrderIso.symm_apply_apply, OrderIso.symm_apply_apply, le_div_iff₀' (sub_pos.mpr s.subluminal)]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr hab),
      abs_of_nonneg (sub_nonneg.mpr ((s.position w hu).monotone hab))]
    exact (s.position_bounds w hu hab).1
  · rw [abs_sub_comm, abs_sub_comm (s.position w hu b),
      abs_of_nonneg (sub_nonneg.mpr hba),
      abs_of_nonneg (sub_nonneg.mpr ((s.position w hu).monotone hba))]
    exact (s.position_bounds w hu hba).1

theorem bend_inverse_le (w : Path) (hu : |u| ≤ R) (x y : ℝ) :
    |pathBend h τ k w ((s.position w hu).symm x) - pathBend h τ k w ((s.position w hu).symm y)| ≤
      |k| / (1-R*|k|) * |x-y| := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  exact (pathBend_sub_le k w _ _ s.step s.shoulder s.short).trans
    (mul_le_mul_of_nonneg_left (s.inverse_le w hu y x) (abs_nonneg _))

theorem hasDerivAt_profile (w : Path) (hu : |u| ≤ R) (C : ℝ) {f : ℝ → ℝ}
    (hf : ∀ a, f (s.position w hu a) =
      C + pathDrift h τ k w a + u * (pathBend h τ k w a)^2) (x : ℝ) :
    HasDerivAt f (2 * pathBend h τ k w ((s.position w hu).symm x)) x := by
  rw [hasDerivAt_iff_isLittleO]
  refine IsBigO.trans_isLittleO ?_ (isLittleO_pow_sub_sub x (m := 2) (by decide))
  refine IsBigO.of_bound ((|k| + R*|k|^2)/(1-R*|k|)^2) (Eventually.of_forall fun y => ?_)
  simp only [Real.norm_eq_abs, smul_eq_mul, abs_sq]
  let B := pathBend h τ k w
  let D := pathDrift h τ k w
  let X := s.position w hu
  have hd := quadratic_error (hasDerivAt_pathDrift h τ k w)
    (fun a b => pathBend_sub_le k w a b s.step s.shoulder s.short)
  obtain ⟨a,rfl⟩ := X.surjective x
  obtain ⟨b,rfl⟩ := X.surjective y
  have hxy := s.inverse_le w hu (X a) (X b)
  change |X.symm (X b) - X.symm (X a)| ≤ _ at hxy
  rw [X.symm_apply_apply, X.symm_apply_apply] at hxy
  have hb := pathBend_sub_le k w b a s.step s.shoulder s.short
  have hu' := mul_le_mul hu (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _) s.radius.le
  rw [← abs_pow, ← abs_mul, mul_pow] at hu'
  have he : f (X b) - f (X a) - (X b - X a) * (2 * B (X.symm (X a))) =
      (D b - D a - 2*(b-a)*B a) + u * (B b - B a)^2 := by
    rw [X.symm_apply_apply]
    unfold X B D
    rw [hf, hf, position_apply, position_apply]
    ring
  rw [he]
  have hR := s.radius
  refine (abs_add_le _ _).trans ((add_le_add (hd a b) hu').trans ?_)
  have hc := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxy 2)
    (by positivity : 0 ≤ |k| + R*|k|^2)
  rw [div_pow] at hc
  rw [← sq_abs (b-a), ← mul_assoc, ← add_mul, div_mul_eq_mul_div,
    mul_div_assoc]
  exact hc

theorem hasDerivAt_upper (w : Path) (x : ℝ) :
    HasDerivAt (s.upperProfile w) (2*pathBend h τ k w ((s.top w).symm x)) x := by
  apply s.hasDerivAt_profile w (abs_of_pos s.radius).le 0
  intro a
  rw [zero_add]
  exact s.upperProfile_top w a

theorem hasDerivAt_lower (w : Path) (x : ℝ) :
    HasDerivAt (s.lowerProfile w) (2*pathBend h τ k w ((s.bottom w).symm x)) x := by
  apply s.hasDerivAt_profile w (u := -R) (by rw [abs_neg, abs_of_pos s.radius]) (2*R)
  intro a
  rw [neg_mul, ← sub_eq_add_neg]
  exact s.lowerProfile_bottom w a

theorem upper_error (w : Path) (x y : ℝ) :
    |s.upperProfile w y - s.upperProfile w x - 2*(y-x)*pathBend h τ k w ((s.top w).symm x)| ≤
      |k|/(1-R*|k|)*(y-x)^2 :=
  quadratic_error (s.hasDerivAt_upper w) (s.bend_inverse_le w (abs_of_pos s.radius).le) x y

theorem lower_error (w : Path) (x y : ℝ) :
    |s.lowerProfile w y - s.lowerProfile w x - 2*(y-x)*pathBend h τ k w ((s.bottom w).symm x)| ≤
      |k|/(1-R*|k|)*(y-x)^2 :=
  quadratic_error (s.hasDerivAt_lower w)
    (s.bend_inverse_le w (u := -R) (by rw [abs_neg, abs_of_pos s.radius])) x y

end UniqueCFT.Entropy.Pulse.Speed
end
