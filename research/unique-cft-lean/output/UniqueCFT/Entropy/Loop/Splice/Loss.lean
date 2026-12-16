module

public import UniqueCFT.Entropy.Loop.Splice.Cost
import Mathlib.Tactic.Linarith

/-! A jointly measurable representative for the upper repair payment.
The equality to the original absolute mismatch holds on the whole
physical range of the experiment. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Splice

open Set Real MeasureTheory Geometry ArcLoop Shoulder

def difference (S : Finset Site → ℝ) (N R r β ψ φ : ℝ) :=
  |angular S (N*R+N*r) (N*r) ψ φ -
    Repair.readAt S (joint (N*r) β (N*R) β) (N*r) β φ|

def loss (S : Finset Site → ℝ) (N R r β : ℝ) :=
  (R+r) * (β/2 * angleAverage (fun ψ =>
    N^2*r * ∫ φ in Ioc 0 (β/2), difference S N R r β ψ φ))

variable {N R r β M : ℝ} {S : Finset Site → ℝ}

theorem loss_eq (hs : StripEntropy S M) (hf : Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : β ∈ Ico 0 π) :
    loss S N R r β = Repair.upperLoss S N R r β := by
  simp only [loss,Repair.upperLoss,angleAverage,Repair.mismatch]
  have hh : 3*angleWidth ≤ 4*angleWidth := by linarith only [angleWidth_pos]
  rw [intervalIntegral.integral_of_le hh,intervalIntegral.integral_of_le hh]
  congr 3
  apply setIntegral_congr_fun measurableSet_Ioc
  intro ψ hψ
  have ha : ψ ∈ Icc 0 (π/2) := by
    unfold angleWidth at hψ
    exact ⟨by linarith only [hψ.1,pi_pos], by linarith only [hψ.2]⟩
  dsimp only
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioc
  intro φ hφ
  dsimp only
  rw [difference,Repair.upper_side hs hf he hn hr hg ha hb.2
    ⟨hφ.1.le,hφ.2.trans (half_le_self hb.1)⟩]

theorem loss_nonneg (S : Finset Site → ℝ) (N : ℝ) (hr : 0 ≤ r) (hg : 0 ≤ R+r)
    (hb : 0 ≤ β) : 0 ≤ loss S N R r β := by
  apply mul_nonneg hg
  apply mul_nonneg (div_nonneg hb zero_le_two)
  rw [angleAverage,intervalIntegral.integral_of_le (by linarith only [angleWidth_pos] :
    3*angleWidth ≤ 4*angleWidth)]
  exact mul_nonneg (inv_nonneg.mpr angleWidth_pos.le) (integral_nonneg fun _ =>
    mul_nonneg (mul_nonneg (sq_nonneg N) hr) (integral_nonneg fun _ => abs_nonneg _))

section Parameter
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {N R r β ψ φ : Ω → ℝ}

theorem measurable_difference (S : Finset Site → ℝ) (hn : Measurable N)
    (hR : Measurable R) (hr : Measurable r) (hb : Measurable β)
    (hψ : Measurable ψ) (hφ : Measurable φ) :
    Measurable (fun x => difference S (N x) (R x) (r x) (β x) (ψ x) (φ x)) := by
  have hu := hn.mul hr
  have hv := hn.mul hR
  have he : Measurable (fun x => Shoulder.rise (N x*r x) (φ x)) :=
    hu.mul (measurable_const.sub (measurable_cos.comp hφ))
  exact continuous_abs.measurable.comp ((angular_family S (hv.add hu) hu hψ hφ).sub
    (TwoSided.measurable_pressure S (measurable_joint hu hb hv hb)
      (measurable_point hu hb he).neg))

theorem observed_loss (hm : SiteBound S M) (hn : Observed μ N)
    (hR : Observed μ R) (hr : Observed μ r) (hb : Observed μ β) :
    Observed μ (fun x => loss S (N x) (R x) (r x) (β x)) := by
  apply (hR.add hr).mul
  apply hb.half.mul
  apply Observed.angle
  change Observed (μ.prod sectorLaw) (fun p => N p.1 ^ 2 * r p.1 *
    ∫ φ in Ioc 0 (β p.1 / 2), difference S (N p.1) (R p.1) (r p.1) (β p.1) p.2 φ)
  have hh := (((hn.mul hn).mul hr).left sectorLaw)
  simp_rw [sq]
  apply hh.mul
  apply (hb.half.left sectorLaw).window
  · exact measurable_difference S (hn.measurable.comp measurable_fst.fst)
      (hR.measurable.comp measurable_fst.fst) (hr.measurable.comp measurable_fst.fst)
      (hb.measurable.comp measurable_fst.fst) measurable_fst.snd measurable_snd
  have hM := (abs_nonneg _).trans (hm 0 ∅)
  refine ⟨M+M,add_nonneg hM hM,.of_forall fun p φ => ?_⟩
  rw [difference,abs_abs]
  exact (abs_sub _ _).trans (add_le_add (angular_bound hm _ _ _ _)
    (TwoSided.pressure_bound hm _ _))

end Parameter
end UniqueCFT.Entropy.Sweep.Splice
end
