module

public import StressTensor.IsingIII.EvenPair.Truncate.Estimate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single small positive weight offsets the polynomial growth of
all translated sixth moments. The reciprocal weight is harmless for
the rapidly decreasing quadratic truncation error. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Truncate

open Filter MeasureTheory Metric UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile) (hK : RepresentsSeparatedMoments (Probe.law μ p) K)

theorem scale_right : Tendsto HeatField.scale atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨HeatField.scale_tendsto,
    Eventually.of_forall fun n => (HeatField.scale_mem n).1⟩

theorem weighted_majorant (A C β : ℝ) :
    Tendsto (fun n => (HeatField.scale n ^ (1 + 3 * |β|))^2 *
      (15 * (A * (C * HeatField.scale n ^ (-β)))^6)) atTop (𝓝 0) := by
  let ε := 1 + 3 * |β|
  let d := ε * ((2 : ℕ) : ℝ) + -β * ((6 : ℕ) : ℝ)
  have hd : 0 < d := by
    unfold d ε
    push_cast
    linarith [le_abs_self β]
  have ht := (HeatField.scale_tendsto.rpow_const (p := d) (Or.inr hd.le)).const_mul
    (15 * (A*C)^6)
  rw [Real.zero_rpow hd.ne', mul_zero] at ht
  apply ht.congr
  intro n
  have hp := (HeatField.scale_mem n).1
  unfold d ε
  rw [Real.rpow_add hp, Real.rpow_mul_natCast hp.le, Real.rpow_mul_natCast hp.le]
  ring

include M hK in
theorem cost_decay :
    ∃ r : ℕ → ℝ, (∀ n, 0 < r n) ∧ ∀ X : Plane.Place,
      Tendsto (fun n => ∫ ω, cost (r n) (Plane.logHeight K (HeatField.scale n))
        (F.limit hμ (Point.window X n) ω) ∂(Probe.law μ p).toMeasure) atTop (𝓝 0) := by
  obtain ⟨A, hA, hF⟩ := window_bound hμ F hK
  obtain ⟨C, β, hC, hg⟩ := UniqueCFT.Magnetic.radial_control (ν := ν) hμ hK
  let ε := 1 + 3 * |β|
  let r (n : ℕ) := HeatField.scale n ^ ε
  have hε : 0 < ε := by unfold ε; positivity
  have ht : Tendsto (fun n => (r n)⁻¹ * vacuumError M hμ F hK (HeatField.scale n))
      atTop (𝓝 0) :=
    (Plane.logCutoff_rapid F hμ hK M.reconstruction ε hε).comp scale_right
  have hm := (((ht.pow 2).add (weighted_majorant A C β)).const_mul 2)
  rw [zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add, mul_zero] at hm
  refine ⟨r, fun n => Real.rpow_pos_of_pos (HeatField.scale_mem n).1 ε, fun X => ?_⟩
  refine squeeze_zero' (Eventually.of_forall fun _ => integral_nonneg fun _ =>
    cost_nonneg _ _ _) ?_ hm
  filter_upwards [scale_right.eventually hg] with n hn
  refine (cost_bound M hμ F hK (r n) X n).2.trans ?_
  have hw := (hF X n).trans (mul_le_mul_of_nonneg_left hn.2 hA)
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw 6) (by norm_num))
      (sq_nonneg _))) zero_le_two

#check @scale_right
#print axioms scale_right
#check @weighted_majorant
#print axioms weighted_majorant
#check @cost_decay
#print axioms cost_decay

end StressTensor.IsingIII.EvenPair.Truncate
end
