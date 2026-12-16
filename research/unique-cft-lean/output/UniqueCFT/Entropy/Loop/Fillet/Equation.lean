module

public import UniqueCFT.Entropy.Loop.Fillet.Opening
import Mathlib.Tactic.Ring

/-! Exact angle increments on the original strip entropy. The only
price common to the two traversals is the flat reference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set MeasureTheory Real TwoSided Filter

variable {S : Finset Site → ℝ} {s u v β M η C : ℝ}
    (h : StripEntropy S M) (hi : UnitForce S η)
    (hg : Balance S η) (hf : ForceControl (force S) η C)
    (hs : 0 < s) (hu : 0 < u) (hb : β ∈ Ioc 0 η) (hη : η ≤ 1/2)

include hf hs hu hb in
theorem angular_force_integrable : IntegrableOn (force S s u) (Ioc 0 β) := by
  refine Integrable.of_bound ((measurable_force S).comp
    (show Measurable (fun t : ℝ => ((s,u),t)) by fun_prop)).aestronglyMeasurable
      (force S s u β) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have hp : t ∈ Ioc 0 η := ⟨ht.1,ht.2.trans hb.2⟩
  change ‖force S s u t‖ ≤ _
  rw [Real.norm_of_nonneg (hf.nonneg _ _ hs hu _ hp)]
  exact hf.mono _ _ hs hu hp hb ht.2

include h hi hg hf hs hu hb hη

theorem angleWork_eq :
    angleWork S s u β =
      (s+u) * (stripCeiling S / 2 * (β - sin β) - ∫ t in Ioc 0 β, force S s u t) := by
  have hj := angular_force_integrable hf hs hu hb
  have hc := (continuous_cos.integrableOn_Icc (a := 0) (b := β) (μ := volume)).mono_set
    Ioc_subset_Icc_self
  have h₁ : IntegrableOn (fun _ => (1:ℝ)) (Ioc 0 β) := integrable_const _
  have hh : β - sin β = ∫ t in Ioc 0 β, 1 - cos t := by
    rw [integral_sub h₁ hc,setIntegral_const,Real.volume_real_Ioc,sub_zero,
      max_eq_left hb.1.le,smul_eq_mul,mul_one,←intervalIntegral.integral_of_le hb.1.le,
      integral_cos,sin_zero,sub_zero]
  have hk : IntegrableOn (fun t => stripCeiling S / 2 * (1 - cos t)) (Ioc 0 β) :=
    (h₁.sub hc).const_mul _
  rw [hh,←integral_const_mul,←integral_sub hk hj,←integral_const_mul]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have hp : t ∈ Ioc 0 η := ⟨ht.1,ht.2.trans hb.2⟩
  obtain ⟨hv,he,_⟩ := hi.joint h hg hs hu hp
  exact (integral_velB S hs hu ⟨ht.1,hp.2.trans hη⟩ hv).2.trans (congrArg ((s+u) * ·) he)

theorem angleWork_sub (he : ExteriorDecay S) (hv : s ≤ v)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ T in atTop, ∀ N : ℝ, ∃ l q H : ℝ,
      max N T < l ∧ max N T < q ∧ max N T < H ∧ depth v u β < H ∧
        toll S l q H T (v+u) (depth v u β) ≤ ε) :
    IntegrableOn (radiusRate S u β) (Ioc s v) ∧
    angleWork S v u β - angleWork S s u β = ∫ r in Ioc s v, radiusRate S u β r := by
  have ha := angle_expense h hi hg hf hs hu hb hη he (add_le_add_left hv u)
  have hb' := angle_expense h hi hg hf (hs.trans_le hv) hu hb hη he le_rfl
  obtain ⟨hj,hz⟩ := radial_expense h hi hg hf hs hu hb hη he hv le_rfl
  have hd : depth s u β ≤ depth v u β :=
    mul_le_mul_of_nonneg_right (add_le_add_left hv _) (sub_nonneg.mpr (cos_le_one _))
  rw [work_concat ha hz hb' hd hr,add_sub_cancel_left]
  exact ⟨hj,rfl⟩

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
