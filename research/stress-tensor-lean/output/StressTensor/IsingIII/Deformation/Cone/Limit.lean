module

public import StressTensor.IsingIII.Deformation.Basic
import UniqueCFT.Conformal.Radial.Strong
import UniqueCFT.Field.TwoPointGeometry
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FunProp

/-! Strict differentiability controls a short secant when both the
starting point and the direction move. The resulting neighborhood
for the normalized kernel ratio is independent of the step. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation.Change

open Filter Asymptotics QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

variable {F : Change} {p e : Point 2} {Δ : ℝ}
    {ι : Type*} {l : Filter ι} {y u : ι → Point 2} {s : ι → ℝ}

private theorem tendsto_secant (F : Change)
    (hy : Tendsto y l (𝓝 p)) (hu : Tendsto u l (𝓝 e)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun i => (s i)⁻¹ • (F.φ (y i + s i • u i) - F.φ (y i))) l
      (𝓝 (fderiv ℝ F.φ p e)) := by
  have hx := hy.add ((tendsto_nhdsWithin_iff.mp hs).1.smul hu)
  rw [zero_smul, add_zero] at hx
  have he := (F.smooth.hasStrictFDerivAt (x := p) (by simp)).isLittleO.comp_tendsto
    (hx.prodMk_nhds hy)
  simp only [Function.comp_def, add_sub_cancel_left] at he
  have hb : (fun i => s i • u i) =O[l] s := by
    refine isBigO_iff.mpr ⟨‖e‖ + 1, ?_⟩
    filter_upwards [hu.norm.eventually_le_const (lt_add_one _)] with i hi
    rw [norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right hi (norm_nonneg _)
  have ht := (he.trans_isBigO hb).tendsto_inv_smul_nhds_zero.add
    (((fderiv ℝ F.φ p).continuous.tendsto e).comp hu)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with i hi
  rw [map_smul, smul_sub, inv_smul_smul₀ (show 0 < s i from hi).ne',
    Function.comp_apply, sub_add_cancel]

/-- The moving-segment limit in a prescribed unit direction. -/
theorem tendsto_ratio (Δ : ℝ) (he : radius e = 1) (hD : fderiv ℝ F.φ p e ≠ 0)
    (hy : Tendsto y l (𝓝 p)) (hu : Tendsto u l (𝓝 e)) (hs : Tendsto s l (𝓝[>] 0)) :
    Tendsto (fun i => F.ratio Δ (y i + s i • u i) (y i)) l
      (𝓝 (F.a p * F.a p * radius (fderiv ℝ F.φ p e) ^ (-2 * Δ))) := by
  have hx := hy.add ((tendsto_nhdsWithin_iff.mp hs).1.smul hu)
  rw [zero_smul, add_zero] at hx
  have hr : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have ht := ((hr.tendsto _).comp (tendsto_secant F hy hu hs)).div
    ((hr.tendsto _).comp hu) (by rw [he]; exact one_ne_zero)
  rw [he, div_one] at ht
  have ha := F.amplitude.continuous.tendsto p
  refine (((ha.comp hx).mul (ha.comp hy)).mul
    (ht.rpow_const (p := -2 * Δ) (.inl (UniqueCFT.radius_pos_of_ne _ hD).ne'))).congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with i hi
  have hsi : 0 < s i := hi
  simp only [Function.comp_apply, Pi.div_apply, ratio, add_sub_cancel_left,
    UniqueCFT.Radial.radius_scale hsi, UniqueCFT.Radial.radius_scale (inv_pos.mpr hsi),
    inv_mul_eq_div, div_div]

end StressTensor.IsingIII.Deformation.Change
end
