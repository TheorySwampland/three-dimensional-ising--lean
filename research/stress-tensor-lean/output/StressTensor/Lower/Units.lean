module

public import StressTensor.Lower.Detection
import QFTModel.Ising3D.QuantumFieldTheory.Definition.SeparatedKernel

/-! Compare the normalized magnetic law of the Ward identity and the
variance probe law carrying the shell representatives. Only the two
external magnetic evaluations contribute factors of the field unit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower

open MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {μ η : FieldLaw} {Δ c : ℝ} {S : Ward.Reading} {B : Insertion μ}

/-- A single tensor insertion separated from two magnetic tests in
physical field units. No magnetic contact rule is needed here. -/
def Represents (B : Insertion μ) (S : Ward.Reading) (c : ℝ) : Prop :=
  ∀ (f : Fin 2 → RealTest) (H : Point 2 → Tensor) (r : ℝ), IsCompactFamily f →
    IsTensorTest H → 0 < r →
    (∀ x ∈ tsupport H, ∀ i, ∀ y ∈ tsupport (f i : Point 2 → ℝ), 2 * r < ‖y - x‖) →
    (c⁻¹) ^ 2 * S 2 H f =
      ∫ x, ∫ φ, B x r (H x) φ * (∏ i, φ (f i)) ∂μ.toMeasure

theorem reads_of_displacement (hc : 0 < c) (he : η = μ.map (fun φ => c • φ))
    (hr : Represents B S c)
    (ht : ∀ f : Fin 2 → RealTest, IsCompactFamily f → ∀ v : Fin 3 → RealTest,
      IsCompactFamily v → divergence v = 0 → S 2 (strain v) f = Ward.response η Δ v f) :
    Reads B := by
  intro R f g v h hv
  have hpair := hr ![f,g] (strain v) (R/2) h.compact (Ward.strain_test hv.compact)
    (half_pos h.positive) (fun x hx i y hy =>
      by linarith only [h.positive, h.separated hv hx i y hy])
  rw [ht _ h.compact v hv.compact hv.solenoidal, h.response hv, he,
    mixedMoment_rescale, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hc.ne')] at hpair
  rw [h.response hv]
  simpa only [pairing, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using hpair

theorem reads_of_translation (hc : 0 < c) (he : η = μ.map (fun φ => c • φ))
    (hr : Represents B S c) (ht : Ward.IsTranslation η S) : Reads B :=
  reads_of_displacement (Δ := 0) hc he hr (fun f hf v hv _ => ht _ f hf v hv)

theorem reads_of_ward {T : StressInsertion}
    (hc : 0 < c) (he : η = μ.map (fun φ => c • φ))
    (hr : Represents B T.smeared c) (ht : HasWardIdentity η Δ T) : Reads B :=
  reads_of_displacement (Δ := Δ) hc he hr (fun f hf v hv _ => ht _ f hf v hv)

end StressTensor.Lower
end
