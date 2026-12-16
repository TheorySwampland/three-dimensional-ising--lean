module

public import UniqueCFT.Selection.PotentialSectorArc
public import UniqueCFT.Selection.PotentialSectorTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Subtract the unshifted straight arm from the isolated discrepancy.
Summation of the smaller sectors produces no extra straight-arm mass
beyond the power-weighted charge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real Filter

variable {S : Finset Site → ℝ} {M β r : ℝ} {L : ℝ → ℝ}

def smallCharge (S : Finset Site → ℝ) (β t : ℝ) :=
  ∫ θ in Ioc 0 (β/4), Sector.growth θ * Inner.fullCharge S (exp t) θ

theorem discrepancy_eq (h : StripEntropy S M) (hb : 0 < β) (r : ℝ) :
    discrepancy S r β = (∫ θ in Ioc 0 (β/4), arc S r (β/2) θ) -
      ∫ θ in Ioc 0 (β/4), arc S r β θ := by
  have ht : 0 ≤ β / 4 := div_nonneg hb.le (by norm_num)
  rw [discrepancy, intervalIntegral.integral_of_le ht, ←integral_const_mul,
    ←integral_sub (arc_integrable h r (β/2) ht) (arc_integrable h r β ht)]
  apply integral_congr_ae
  refine .of_forall fun θ => ?_
  unfold arc
  ring

theorem charge_le_arc (h : StripEntropy S M) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hr : 0 < r) (hb : β ∈ Ioo 0 π) :
    (∫ θ in Ioc 0 (β/4), Inner.fullCharge S r θ) ≤
      ∫ θ in Ioc 0 (β/4), arc S r β θ := by
  have ht : 0 ≤ β / 4 := div_nonneg hb.1.le (by norm_num)
  apply integral_mono_ae (charge_integrable h r _) (arc_integrable h r _ ht)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
  rw [arc,mul_left_comm,←mul_assoc]
  exact isolated_fullCharge h hf he hr hb.1 hb.2 ⟨hθ.1,by linarith only [hθ.2,hb.1]⟩

theorem discLog_le (h : StripEntropy S M) (he : ExteriorDecay S)
    (hf : Inner.FlipInvariant S) (hb : β ∈ Ioo 0 π) (hT : β / 4 ≤ 1)
    (hL : Measurable L) (hp : ∀ b ∈ Ioc 0 (β/4), 0 ≤ L b)
    (t : ℝ) (hi : IntegrableOn (fun b => 2/b * shellLog S L β b t) (Ioc 0 (β/4))) :
    discLog S β t ≤ Sector.sumError (β/4) (shellLog S L β) t + smallCharge S β t := by
  have hu := arc_bound h he (exp_pos t) hb hT hL hp hi
  have hv := charge_le_arc h he hf (exp_pos t) hb
  rw [discLog,discrepancy_eq h hb.1]
  simp only [Sector.sumError,smallCharge,shellLog] at *
  unfold Sector.error at hu
  linarith only [hu,hv]

end UniqueCFT.Selection.WingMotion
end
