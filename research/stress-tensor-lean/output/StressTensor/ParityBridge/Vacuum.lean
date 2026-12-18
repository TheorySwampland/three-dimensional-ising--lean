module

public import UniqueCFT.Conformal.Radial.Spectrum
public import UniqueCFT.Conformal.Radial.Vacuum
public import UniqueCFT.Conformal.Radial.EvenMean
import Mathlib.Tactic.Linarith

/-! Strong convergence of radial transfer to the vacuum projection.
The finite spectral expansion supplies existence of a limit. Invariance
at time one and the separated-record bound identify its value. -/

@[expose] public section
noncomputable section
namespace StressTensor.ParityBridge

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hs : IsScaleCovariant μ Δ}

private theorem decay {d : ℝ} (hd : 0 < d) :
    Tendsto (fun t : ℝ => Real.exp (-t*d)) atTop (𝓝 0) := by
  simpa only [Function.comp_def, id_eq, neg_mul, mul_comm d] using
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hd)

theorem transfer_limit (M : LowModes hs) (x : Space μ) :
    ∃ y : Space μ, Tendsto (fun t => S hs t x) atTop (𝓝 y) := by
  let z := fun d => if d = 0 then M.part d x else 0
  let F := fun t : ℝ => ∑ d ∈ M.levels, Real.exp (-t*d) • M.part d x
  have ht : Tendsto F atTop (𝓝 (∑ d ∈ M.levels, z d)) := by
    refine tendsto_finsetSum _ fun d hd => ?_
    rcases (M.range d hd).1.eq_or_lt with h | h
    · subst d
      simp [z]
    · simpa [z, h.ne'] using (decay h).smul (tendsto_const_nhds (x := M.part d x))
  have he : Tendsto (fun t => S hs t x - F t) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hb := (decay (show 0 < 3 + M.gap by linarith [M.positive])).mul_const ‖x‖
    rw [zero_mul] at hb
    refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t th
    exact M.error t th x
  exact ⟨_,by simpa only [sub_add_cancel, zero_add] using he.add ht⟩

theorem transfer_vacuum (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (x : Space μ) :
    Tendsto (fun t => S hcf.1 t x) atTop (𝓝 ((∫ ω, x.val ω ∂μ.toMeasure) • vacuum μ)) := by
  obtain ⟨M⟩ := lowModes hμ hcf
  obtain ⟨y,hy⟩ := transfer_limit M x
  have hτ : Tendsto (fun t : ℝ => 1+t) atTop atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [eventually_ge_atTop b] with t ht
    linarith
  have hfix : S hcf.1 1 y = y := by
    refine tendsto_nhds_unique_of_eventuallyEq
      (((S hcf.1 1).continuous.tendsto y).comp hy) (hy.comp hτ) ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (S_add_apply hμ hcf zero_le_one ht x).symm
  have hm : (∫ ω, y.val ω ∂μ.toMeasure) = ∫ ω, x.val ω ∂μ.toMeasure := by
    rw [mean_vacuum]
    refine tendsto_nhds_unique_of_eventuallyEq (hy.inner tendsto_const_nhds)
      tendsto_const_nhds (.of_forall fun t => ?_)
    exact (mean_vacuum _).symm.trans (mean_S hcf.1 t x)
  have hc := fixed_constant hμ one_pos hfix
  rw [hm] at hc
  have he : y = (∫ ω, x.val ω ∂μ.toMeasure) • vacuum μ := by
    apply Subtype.ext
    apply Lp.ext
    change y.val =ᵐ[μ.toMeasure] ⇑((∫ ω, x.val ω ∂μ.toMeasure) • (vacuum μ).val)
    filter_upwards [hc, Lp.coeFn_smul (∫ ω, x.val ω ∂μ.toMeasure) (vacuum μ).val,
      Lp.coeFn_const 2 μ.toMeasure (1:ℝ)] with ω h h' h''
    rw [h, h']
    change _ = _ * Lp.const 2 μ.toMeasure (1:ℝ) ω
    rw [h'', Function.const_apply, mul_one]
  rwa [← he]

theorem transfer_inner (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    (x y : Space μ) :
    Tendsto (fun t => ⟪S hcf.1 t x, y⟫) atTop
      (𝓝 ((∫ ω, x.val ω ∂μ.toMeasure) * ∫ ω, y.val ω ∂μ.toMeasure)) := by
  have h : Tendsto (fun t => ⟪S hcf.1 t x, y⟫) atTop
      (𝓝 ⟪(∫ ω, x.val ω ∂μ.toMeasure) • vacuum μ, y⟫) :=
    (transfer_vacuum hμ hcf x).inner tendsto_const_nhds
  rw [sphere_smul_left, real_inner_comm y (vacuum μ), ← mean_vacuum] at h
  exact h

end StressTensor.ParityBridge
end
