module

public import UniqueCFT.Selection.PotentialSectorError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The actual isolated pressure at the smaller opening is tested
against a finite straight arm at the translated angle. After summing
the sectors only a power-weighted part of the full charge remains. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.WingMotion

open Entropy Entropy.Sweep Entropy.Sweep.Shoulder MeasureTheory Set Real Filter

variable {S : Finset Site → ℝ} {M β r T v θ : ℝ} {L : ℝ → ℝ}

def arc (S : Finset Site → ℝ) (r β θ : ℝ) :=
  sin θ * (r^2 * isolated S r β θ)

theorem arc_measurable (h : StripEntropy S M) (r β : ℝ) : Measurable (arc S r β) :=
  measurable_sin.mul (measurable_const.mul (measurable_isolated h measurable_const β measurable_id))

theorem arc_integrable (h : StripEntropy S M) (r β : ℝ) (hT : 0 ≤ T) :
    IntegrableOn (arc S r β) (Ioc 0 T) := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp
  exact ((integrable_isolated h.site r β 0 T).const_mul (r^2)).continuousOn_mul
    continuous_sin.continuousOn

theorem arc_nonneg (h : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r)
    (hb : β ∈ Ioo 0 π) (ht : θ ∈ Ioc 0 β) : 0 ≤ arc S r β θ :=
  mul_nonneg (sin_pos_of_pos_of_lt_pi ht.1 (ht.2.trans_lt hb.2)).le
    (mul_nonneg (sq_nonneg _) (isolated_nonneg h he hr hb.1 hb.2 ⟨ht.1.le,ht.2⟩))

theorem charge_le (h : StripEntropy S M) (hr : 0 < r) (hv : 0 ≤ v)
    (ht : θ ∈ Ioo 0 π) :
    sin θ * (r^2 * Inner.capDrop S r v θ) ≤ Inner.fullCharge S r θ := by
  rw [mul_left_comm, ←mul_assoc]
  apply ge_of_tendsto (Inner.capCharge_tendsto h.submod h.site hr ht)
  filter_upwards [eventually_ge_atTop v] with u hu
  exact Inner.capCharge_mono h.submod h.site hr ht hv (hv.trans hu) hu

theorem charge_nonneg (h : StripEntropy S M) (hr : 0 < r) (ht : θ ∈ Ioo 0 π) :
    0 ≤ Inner.fullCharge S r θ :=
  ge_of_tendsto (Inner.capCharge_tendsto h.submod h.site hr ht)
    ((eventually_ge_atTop (0 : ℝ)).mono fun _ hv =>
      Inner.capCharge_nonneg h.submod h.site hr hv ht)

theorem charge_integrable (h : StripEntropy S M) (r T : ℝ) :
    IntegrableOn (Inner.fullCharge S r) (Ioc 0 T) := by
  refine Integrable.of_bound (Inner.measurable_fullCharge S r).aestronglyMeasurable
    (r^2 * (2*M)) (.of_forall fun θ => ?_)
  rw [Real.norm_eq_abs]
  exact Inner.fullCharge_abs_le h.site r θ

theorem arc_bound (h : StripEntropy S M) (he : ExteriorDecay S) (hr : 0 < r)
    (hb : β ∈ Ioo 0 π) (hT : β/4 ≤ 1) (hL : Measurable L)
    (hp : ∀ b ∈ Ioc 0 (β/4), 0 ≤ L b)
    (hi : IntegrableOn (Sector.error (β/4) (shell S L β r)) (Ioc 0 (β/4))) :
    (∫ θ in Ioc 0 (β/4), arc S r (β/2) θ) ≤
      (∫ b in Ioc 0 (β/4), Sector.error (β/4) (shell S L β r) b) +
      (∫ θ in Ioc 0 (β/4), Inner.fullCharge S r θ) +
      ∫ θ in Ioc 0 (β/4), Sector.growth θ * Inner.fullCharge S r θ := by
  have ht : 0 ≤ β / 4 := div_nonneg hb.1.le (by norm_num)
  have hh : β / 2 < π := (half_lt_self hb.1).trans hb.2
  have hu : β/4 ≤ β/2 := by linarith only [hb.1]
  refine Sector.sum hT (arc_measurable h _ _) (arc_integrable h _ _ ht)
    (fun θ hθ => arc_nonneg h he hr ⟨half_pos hb.1,hh⟩ ⟨hθ.1,hθ.2.trans hu⟩)
    (Inner.measurable_fullCharge _ _) (charge_integrable h r _)
    (fun θ hθ => charge_nonneg h hr ⟨hθ.1,(hθ.2.trans hu).trans_lt hh⟩)
    (fun b hb => shell_integrable h hL β r hb.1 ht) hi ?_
  intro b hb' θ hθ
  have hx := (Sector.core_shift hT hb'.1 hθ).1
  have hφ : θ - Sector.shift b ∈ Ioo 0 π :=
    ⟨hx.1,((hx.2.trans (Sector.core_subset hb'.1 hθ).2).trans hu).trans_lt hh⟩
  exact Sector.split hT hb'.1 hθ
    (mul_nonneg (sq_nonneg r) (Inner.capDrop_nonneg h.submod h.site hr (hp b hb') hφ))
    (charge_le h hr (hp b hb') hφ)

end UniqueCFT.Selection.WingMotion
end
