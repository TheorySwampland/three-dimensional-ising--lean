module

public import UniqueCFT.Analysis.Rigidity.Profile.Configuration
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! An integrable majorant for the tail of a kernel in the inserted
variable. Rescaling the integral preserves the full excess exponent. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile

open MeasureTheory

variable {c : ℝ}

theorem tail_integral (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] (hc : 0 < c) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ (K S : ℝ) (F : Vector → V), 0 ≤ K → 0 < S → Continuous F →
      (∀ z, ‖z‖ ≤ S → F z = 0) → (∀ z, S < ‖z‖ → ‖F z‖ ≤ K / ‖z‖^(3+c)) →
      Integrable F ∧ ‖∫ z, F z‖ ≤ J * K / S^c := by
  let W := fun y : Vector => (1+‖y‖)^(-(3+c))
  have hw : Integrable W := integrable_one_add_norm (by simp [Vector,hc])
  have hw' (y) : 0 ≤ W y := by unfold W; positivity
  have hi : 0 ≤ ∫ y, W y := integral_nonneg hw'
  refine ⟨2^(3+c) * ∫ y, W y,by positivity,?_⟩
  intro K S F hK hS hF hz hu
  let g := fun y : Vector => F (S • y)
  let D := K * 2^(3+c) / S^(3+c)
  have hd : 0 ≤ D := by unfold D; positivity
  have hg (y : Vector) : ‖g y‖ ≤ D * W y := by
    by_cases hy : ‖y‖ ≤ 1
    · have hy' : ‖S • y‖ ≤ S := by
        rw [norm_smul_of_nonneg hS.le]
        exact mul_le_of_le_one_right hS.le hy
      rw [show g y = 0 from hz _ hy',norm_zero]
      exact mul_nonneg hd (hw' y)
    have hy' : 1 < ‖y‖ := lt_of_not_ge hy
    have hs : S < ‖S • y‖ := by rw [norm_smul_of_nonneg hS.le]; exact lt_mul_of_one_lt_right hS hy'
    have hp : 0 < ‖y‖ := zero_lt_one.trans hy'
    have hq : (1+‖y‖)^(3+c) ≤ (2:ℝ)^(3+c) * ‖y‖^(3+c) := by
      rw [←Real.mul_rpow (by norm_num) hp.le]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by positivity)
    refine (hu _ hs).trans ?_
    unfold D W
    rw [norm_smul_of_nonneg hS.le,Real.mul_rpow hS.le hp.le,Real.rpow_neg (by positivity),
      ←div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      _ ≤ K * (S^(3+c) * (2^(3+c)*‖y‖^(3+c))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hq (by positivity)) hK
      _ = _ := by ring
  have hd' := hw.const_mul D
  have hg' : Integrable g := hd'.mono'
    (hF.comp (show Continuous (fun y : Vector => S • y) by fun_prop)).aestronglyMeasurable
    (Filter.Eventually.of_forall hg)
  refine ⟨(integrable_comp_smul_iff volume F hS.ne').mp hg',?_⟩
  have ht := norm_integral_le_of_norm_le hd' (Filter.Eventually.of_forall hg)
  rw [integral_const_mul] at ht
  have hv : (∫ y, g y) = (S^3)⁻¹ • ∫ z, F z := by
    simpa only [Vector,Module.finrank_pi,Fintype.card_fin] using
      Measure.integral_comp_smul_of_nonneg volume F S (hR := hS.le)
  rw [hv,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)] at ht
  refine ht.trans_eq ?_
  unfold D
  rw [Real.rpow_add hS,show S^(3:ℝ) = S^3 by norm_cast]
  field_simp

end UniqueCFT.Rigidity.Profile
end
