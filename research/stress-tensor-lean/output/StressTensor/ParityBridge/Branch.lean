module

public import StressTensor.ParityBridge.Moment
import Mathlib.MeasureTheory.Integral.Pi

/-! Fubini on one branch of the orbit sums. The field multiplier is
only almost everywhere bounded and measurable. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory UniqueCFT.Sampling StressTensor.Separation
open StressTensor.Orbit (Seed bump smooth continuous_act)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R B : ℝ} {k : ℕ} {u : TemperedField → ℝ} {d : Fin k → Fin 4}
    {f : Fin k → Point 2 → ℝ}

def smoothJoint (r : Seed) (s : ℝ) (hs : 0 < s) (u : TemperedField → ℝ)
    (d g : Fin k → Fin 4) (f : Fin k → Point 2 → ℝ) (ω : TemperedField) (z : Config 2 k) : ℝ :=
  u ω * ((∏ i, f i (z i)) *
    ∏ j : Fin (k*2), ω (bump r s hs (configuration z d g j)))

theorem integrable_smoothJoint (hμ : IsSubsequentialScalingLimit ν p a μ)
    (r : Seed) (s : ℝ) (hs : 0 < s) (hw : ∀ i, Window (d i) R (f i))
    (hu : AEStronglyMeasurable u μ.toMeasure) (hb : ∀ᵐ ω ∂μ.toMeasure, |u ω| ≤ B)
    (g : Fin k → Fin 4) :
    Integrable (Function.uncurry (smoothJoint r s hs u d g f))
      (μ.toMeasure.prod (configurationVolume R k)) := by
  let p := fun (j : Fin (k*2)) (z : Config 2 k) => configuration z d g j
  have hp (j) : Measurable (p j) :=
    (continuous_act _).measurable.comp (measurable_pi_apply _)
  have hi := integrable_center_product r s hs hμ (P := configurationVolume R k) hp
  have hq : QuasiMeasurePreserving Prod.fst
      (μ.toMeasure.prod (configurationVolume R k)) μ.toMeasure :=
    Measure.quasiMeasurePreserving_fst
  have hm : Measurable (fun z : TemperedField × Config 2 k => ∏ i, f i (z.2 i)) :=
    Finset.measurable_fun_prod _ fun i _ =>
      (hw i).continuous.measurable.comp ((measurable_pi_apply i).comp measurable_snd)
  choose C hC hc using fun i => (hw i).bound
  have hM := (hu.comp_quasiMeasurePreserving hq).mul
    (hm.aestronglyMeasurable.mul hi.aestronglyMeasurable)
  refine (hi.norm.const_mul (B * ∏ i, C i)).mono' hM ?_
  filter_upwards [hq.ae hb] with z hz
  simp only [Function.uncurry, smoothJoint, Real.norm_eq_abs, abs_mul, Finset.abs_prod]
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul hz (Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hc i _))
      (Finset.prod_nonneg fun _ _ => abs_nonneg _) ((abs_nonneg _).trans hz))
    (Finset.prod_nonneg fun _ _ => abs_nonneg _)

theorem smoothJoint_field (r : Seed) (s : ℝ) (hs : 0 < s)
    (μ : FieldLaw) (u : TemperedField → ℝ) (d g : Fin k → Fin 4)
    (f : Fin k → Point 2 → ℝ) (z : Config 2 k) :
    (∫ ω, smoothJoint r s hs u d g f ω z ∂μ.toMeasure) =
    (∏ i, f i (z i)) * (∫ ω, u ω *
      ∏ j : Fin (k*2), ω (bump r s hs (configuration z d g j)) ∂μ.toMeasure) := by
  simp only [smoothJoint, mul_left_comm (u _), integral_const_mul]

theorem smoothJoint_space (r : Seed) (s : ℝ) (hs : 0 < s)
    (u : TemperedField → ℝ) (d g : Fin k → Fin 4) (f : Fin k → Point 2 → ℝ)
    (R : ℝ) (ω : TemperedField) :
    (∫ z, smoothJoint r s hs u d g f ω z ∂configurationVolume R k) =
    u ω * ∏ i, smooth r s hs (g i) (op (g i) (d i)) R (f i) ω := by
  unfold smoothJoint configurationVolume smooth
  rw [integral_const_mul]
  congr 1
  rw [← integral_fintype_prod_eq_prod (μ := fun _ : Fin k => localVolume R)
    (fun i x => f i x * (ω (bump r s hs (act (g i) x)) *
      ω (bump r s hs (act (op (g i) (d i)) x))))]
  refine integral_congr_ae (.of_forall fun z => ?_)
  dsimp only
  rw [Finset.prod_mul_distrib, ← finProdFinEquiv.prod_comp
    (fun j => ω (bump r s hs (configuration z d g j))), Fintype.prod_prod_type]
  simp [Fin.prod_univ_two, configuration_apply]

end StressTensor.Cone
end
