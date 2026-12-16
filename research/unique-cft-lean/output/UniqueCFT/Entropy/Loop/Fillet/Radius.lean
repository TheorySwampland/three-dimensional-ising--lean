module

public import UniqueCFT.Entropy.Loop.Fillet.Mass
public import UniqueCFT.Entropy.Loop.ForceWork
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Radius variation of one shoulder. Subtracting the pressure
of the joint shape from the isolated pressure recovers the whole
payment, including its straight continuation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder.Fillet

open Set Real MeasureTheory TwoSided

variable {S : Finset Site → ℝ} {s u β M τ : ℝ}

theorem radiusWork_payment (S : Finset Site → ℝ) (s u : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    s * radiusWork s β (fromLeft S s β u β) = β * payment S s u β := by
  rw [radiusWork,payment,ray,mul_div_cancel₀ _ hb.1.ne']
  have hs := axis_angle_sin hb
  field_simp
  ring

theorem weighted_isolated (hm : SiteBound S M) (s : ℝ) (hb : β ∈ Ioc 0 (1/2:ℝ)) :
    (∫ φ in Ioc 0 β, filletWeight β φ * pressure S (left s β) (-point s β (rise s φ))) =
      (2*tan (β/2)-β) * rootMean S s -
        ∫ φ in Ioc 0 β, filletWeight β φ * isolated S s β φ := by
  have hc : Continuous (filletWeight β) := by unfold filletWeight; fun_prop
  have hw := (hc.integrableOn_Icc (a := 0) (b := β) (μ := volume)).mono_set Ioc_subset_Icc_self
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1.le).mp
    (fillet_integrable hm s β 0 β)
  rw [← fillet_weight_mass hb,← integral_mul_const,
    ← integral_sub (hw.mul_const _) hi]
  exact setIntegral_congr_fun measurableSet_Ioc fun φ _ => by unfold isolated; ring

theorem radius_decomposition (h : StripEntropy S M) (hs : 0 < s)
    (hb : β ∈ Ioc 0 (1/2:ℝ))
    (hi : IntegrableOn (fun y => pressure S (left s β) (-point s β y)) (Ioi 0))
    (hj : IntegrableOn (fun y => pressure S (joint s β u β) (-point s β y)) (Ioi 0))
    (ht : (∫ y in Ioi 0, pressure S (left s β) (-point s β y)) = τ*(1-cos β)) :
    s * radiusWork s β (fun y => pressure S (joint s β u β) (-point s β y)) =
      s * tan (β/2) * (τ*(1-cos β)) - s^2 * (2*tan (β/2)-β) * rootMean S s +
        deficit S s β/2 - β*payment S s u β := by
  have hw := radiusWork_payment S s u hb
  unfold fromLeft at hw
  rw [radiusWork_sub hs hb hi hj, radiusWork_split hs hb hi, ht, weighted_isolated h.site s hb] at hw
  rw [deficit,← hw]
  ring

end UniqueCFT.Entropy.Sweep.Shoulder.Fillet
end
