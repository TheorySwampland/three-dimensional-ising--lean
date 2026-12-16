module

public import UniqueCFT.Model.Report.Null.Reweight
import Mathlib.Tactic.Positivity

/-! Freezing the inner letters of a distant posterior changes neither
side of the mixed pairing beyond the allocated truncation errors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open QFTModel.Ising3D MeasureTheory Filter Lift
open _root_.UniqueCFT.Radial (Ambient)
open scoped Classical RealInnerProductSpace

variable {α : Type} [Fintype α] {f z g w : (Site → α) → ℝ}
    {A B C D E q R : ℝ} {S T : Finset Site} {μ : FieldLaw} {K : Kernel α}

theorem regrid_field (hL : Local K R) (a : α) (u v : Ambient μ) (ht : T ⊆ S)
    (hw : Reads T w) (hq : 0 < q)
    (hb : ∀ x, |w x| ≤ B) (he : ∀ x, q * |g x - w x| ≤ E) (hc : q * ‖u-v‖ ≤ C) :
    q * |⟪readField μ hL a S g,u⟫ - ⟪readField μ hL a T w,v⟫| ≤ E*‖u‖ + C*B := by
  have h₁ : q * ‖readField μ hL a S g - readField μ hL a T w‖ ≤ E := by
    rw [←field_extend μ hL a ht hw,←le_div_iff₀' hq]
    change ‖readLinear μ hL a S g - readLinear μ hL a S w‖ ≤ _
    rw [←map_sub]
    exact readField_norm μ hL a S (fun x => (le_div_iff₀' hq).mpr (he x))
  refine (mul_le_mul_of_nonneg_left
    (abs_sub_le _ ⟪readField μ hL a T w,u⟫ _) hq.le).trans ?_
  rw [mul_add,←inner_sub_left,←inner_sub_right]
  refine add_le_add ((mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm _ _) hq.le).trans ?_) ((mul_le_mul_of_nonneg_left
    (abs_real_inner_le_norm _ _) hq.le).trans ?_)
  · rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  · rw [mul_comm ‖readField μ hL a T w‖,←mul_assoc]
    exact mul_le_mul hc (readField_norm μ hL a T hb)
      (norm_nonneg _) ((mul_nonneg hq.le (norm_nonneg _)).trans hc)

variable [TopologicalSpace α] [DiscreteTopology α] [MeasurableSpace α]
  [MeasurableSingletonClass α] {m : Measure (Site → α)} [IsProbabilityMeasure m]

theorem regrid_table (a : α) (hf : Continuous f) (hz : Continuous z)
    (hg : Reads S g) (hw : Reads T w) (hA : 0 ≤ A) (hD : 0 ≤ D) (hq : 0 < q)
    (ha : ∀ x, |f x| ≤ A) (hb : ∀ x, |w x| ≤ B)
    (hd : ∀ x, q * |f x - z x| ≤ D) (he : ∀ x, q * |g x - w x| ≤ E) :
    q * |(∫ x, f x*g x ∂m) - ∫ x, z x*w x ∂m| ≤ A*E + D*B := by
  let _ : Nonempty α := ⟨a⟩
  have h₁ : Integrable (fun x => f x * g x) m := integrable_reading m (hf.mul hg.continuous)
  have h₂ : Integrable (fun x => z x * w x) m := integrable_reading m (hz.mul hw.continuous)
  rw [←integral_sub h₁ h₂,←Real.norm_eq_abs,←le_div_iff₀' hq]
  refine (norm_integral_le_of_norm_le (integrable_const (μ := m) ((A*E+D*B)/q)) ?_).trans_eq
    (by simp)
  filter_upwards with x
  rw [Real.norm_eq_abs,le_div_iff₀' hq]
  refine (mul_le_mul_of_nonneg_left (abs_sub_le _ (f x * w x) _) hq.le).trans ?_
  rw [←mul_sub,←sub_mul,abs_mul,abs_mul,mul_add,mul_left_comm q |f x|,←mul_assoc q]
  exact add_le_add (mul_le_mul (ha x) (he x) (mul_nonneg hq.le (abs_nonneg _)) hA)
    (mul_le_mul (hd x) (hb x) (abs_nonneg _) hD)

end UniqueCFT.Report.Null
end
