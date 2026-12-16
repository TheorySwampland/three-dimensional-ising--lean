module

public import UniqueCFT.Conformal.Kelvin.Record
import Mathlib.Analysis.Distribution.SchwartzSpace.CompactSupport

/-! Identities of field transformations from local readings. The
exceptional set for a reading may depend on the smooth test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (hermiteBasis)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) {φ ψ : TemperedField → TemperedField}
    (hp : MeasurePreserving φ μ.toMeasure μ.toMeasure)
    (hq : MeasurePreserving ψ μ.toMeasure μ.toMeasure)

include hμ hp hq

theorem eq_of_plane_free
    (h : ∀ f : RealTest, HasCompactSupport ⇑f → (∀ x ∈ tsupport ⇑f, x 0 ≠ 0) →
      ∀ᵐ ω ∂μ.toMeasure, φ ω f = ψ ω f) : φ =ᵐ[μ.toMeasure] ψ := by
  have hc (f : RealTest) (hf : HasCompactSupport ⇑f) :
      ∀ᵐ ω ∂μ.toMeasure, φ ω f = ψ ω f := by
    obtain ⟨u,hu,hl⟩ := exists_plane_removal_ae hμ f hf
    filter_upwards [hp.quasiMeasurePreserving.ae hl,hq.quasiMeasurePreserving.ae hl,
      ae_all_iff.mpr (fun n => h (u n) (hu n).1 (hu n).2.2)] with ω h₁ h₂ he
    exact tendsto_nhds_unique (h₁.congr he) h₂
  have ht (f : RealTest) : ∀ᵐ ω ∂μ.toMeasure, φ ω f = ψ ω f := by
    obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (SchwartzMap.dense_hasCompactSupport f)
    filter_upwards [ae_all_iff.mpr (fun n => hc (u n) (hu n))] with ω he
    exact tendsto_nhds_unique (((φ ω).continuous.tendsto _).comp hl |>.congr he)
      (((ψ ω).continuous.tendsto _).comp hl)
  filter_upwards [ae_all_iff.mpr (fun n => ht (hermiteBasis n))] with ω he
  exact fieldObservations_injective (funext he)

theorem eq_of_good (h : ∀ f : RealTest, Kelvin.Good f →
    ∀ᵐ ω ∂μ.toMeasure, φ ω f = ψ ω f) : φ =ᵐ[μ.toMeasure] ψ :=
  eq_of_plane_free hμ hp hq fun f hf hx => h f ⟨hf,fun he => hx 0 he rfl⟩

end UniqueCFT.Radial
end
