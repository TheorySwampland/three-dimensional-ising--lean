module

public import UniqueCFT.Field.Coupling.Rigid
public import UniqueCFT.Field.MomentDetermination
import IsingI.Universal

/-!
# Rigid invariance of the actual field law

Euclidean covariance of the moment distributions implies equality of
all moments at a single compactly supported test and its pullback.
The convergent characteristic series then gives equality of laws.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Coupling.Rigid

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : Rigid)

theorem mixed_pull (hμ : IsSubsequentialScalingLimit ν p a μ) {n : ℕ}
    (f : Fin n → RealTest) :
    mixedMoment μ (fun i => r.pull (f i)) = mixedMoment μ f := by
  obtain ⟨_, _, _, _, _, _, _, ⟨M, hM, hE, _⟩, _⟩ :=
    IsingI.every_subsequential_limit_is_qft_normalized ν p a μ hμ
  obtain ⟨_, F, hF, he⟩ := hM n f
  obtain ⟨_, G, hG, hg⟩ := hM n (fun i => r.pull (f i))
  have h : M n G = M n F := by
    apply hE n r.Q r.shift r.orthogonal
    intro x
    simp only [hG, hF, r.pull_apply, r.motion_apply]
  exact Complex.ofReal_injective (hg.symm.trans (h.trans he))

theorem power_pull (hμ : IsSubsequentialScalingLimit ν p a μ) (f : RealTest) (n : ℕ) :
    (∫ ω : TemperedField, (ω (r.pull f))^n ∂μ.toMeasure) =
      ∫ ω : TemperedField, (ω f)^n ∂μ.toMeasure := by
  simpa only [mixedMoment, Fin.prod_const] using r.mixed_pull hμ (fun _ : Fin n => f)

/-- The measurable equivalence on fields preserves every subsequential
critical law in its own original normalization. -/
theorem preserving (hμ : IsSubsequentialScalingLimit ν p a μ) :
    MeasurePreserving r.sample μ.toMeasure μ.toMeasure := by
  suffices he : μ.map r.sample = μ from
    ⟨r.sample.measurable, congrArg ProbabilityMeasure.toMeasure he⟩
  apply field_law_ext_of_compact_characteristic
  intro f hf
  have he : fieldCharacteristic (μ.map r.sample) f = fieldCharacteristic μ (r.pull f) := by
    have hc : Continuous (fun ω : TemperedField => Complex.exp ((ω f : ℂ) * Complex.I)) := by
      fun_prop
    rw [fieldCharacteristic, ProbabilityMeasure.toMeasure_map,
      integral_map r.sample.measurable.aemeasurable hc.measurable.aestronglyMeasurable]
    rfl
  rw [he]
  refine (fieldCharacteristic_hasSum hμ (r.pull_compact hf)).unique
    ((fieldCharacteristic_hasSum hμ hf).congr_fun ?_)
  intro n
  rw [r.power_pull hμ f n]

end UniqueCFT.Coupling.Rigid

end
