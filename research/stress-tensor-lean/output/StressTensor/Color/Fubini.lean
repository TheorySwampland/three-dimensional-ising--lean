module

public import StressTensor.Color.Reading
import Mathlib.MeasureTheory.Integral.Pi

/-! Integrability on configuration space before performing the induction
over magnetic slots. Fixed positive radii give a continuous kernel,
including at configurations outside the test support. -/

@[expose] public section
noncomputable section
namespace StressTensor.Color

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open UniqueCFT (productWeight continuous_productWeight)
open StressTensor.Shear.Element

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {n : ℕ} {W : TemperedField → ℝ} {f : Fin n → RealTest}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {u : Space μ}

theorem split_volume {F : Config 2 (n+1) → ℝ} (hi : Integrable F) :
    (∫ z, F z) = ∫ w : Point 2, ∫ z : Config 2 n, F (Fin.cons w z) := by
  have he := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => Point 2) 0).symm
  have hp := (he.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr hi
  refine (he.integral_comp' F).symm.trans ((integral_prod _ hp).trans ?_)
  simp only [Function.comp_def, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv,
    Fin.insertNth_zero, Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq]

theorem fixed_continuous (hu : Mode hs Δ u) (hw : BoundedReading μ W) (ρ : ℝ) :
    Continuous (fun z : Config 2 n =>
      ∫ ω, W ω * ∏ i, point hμ hs u (z i) ρ ω ∂μ.toMeasure) := by
  let X := hw.memLp.toLp W
  let F (z : Config 2 n) : Option (Fin n) → Ambient μ
    | none => X
    | some i => point hμ hs u (z i) ρ
  have hc (i) : Continuous (fun z => F z i) := by
    cases i with
    | none => exact continuous_const
    | some i => exact (point_continuous hμ hs u ρ).comp (continuous_apply i)
  have hb (i) : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ∀ᵐ ω ∂μ.toMeasure, |F z i ω| ≤ C := by
    cases i with
    | none =>
      obtain ⟨C, hC, h⟩ := hw.bound
      refine ⟨C, hC, fun _ => ?_⟩
      filter_upwards [h, hw.memLp.coeFn_toLp] with ω hω he
      exact (congrArg abs he).trans_le hω
    | some i =>
      obtain ⟨C, hC, h⟩ := point_bound hμ hs hu ρ
      exact ⟨C, hC, fun z => h (z i)⟩
  refine (integralProduct_continuous (f := F) hc hb).congr ?_
  intro z
  unfold integralProduct
  apply integral_congr_ae
  filter_upwards [hw.memLp.coeFn_toLp] with ω he
  rw [Fintype.prod_option]
  exact congrArg (· * ∏ i, point hμ hs u (z i) ρ ω) he

theorem fixed_integrable (hu : Mode hs Δ u) (hw : BoundedReading μ W) (ρ : ℝ)
    (hc : ∀ i, HasCompactSupport ⇑(f i)) :
    Integrable (fun z : Config 2 n => (∏ i, f i (z i)) *
      ∫ ω, W ω * ∏ i, point hμ hs u (z i) ρ ω ∂μ.toMeasure) := by
  refine ((continuous_productWeight f).mul (fixed_continuous hμ hs hu hw ρ)).integrable_of_hasCompactSupport ?_
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi (fun i => (hc i).isCompact)) ?_
  intro z hz i _
  have he : productWeight f z ≠ 0 := left_ne_zero_of_mul (Function.mem_support.mp hz)
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp he i (Finset.mem_univ _))

end StressTensor.Color
end
