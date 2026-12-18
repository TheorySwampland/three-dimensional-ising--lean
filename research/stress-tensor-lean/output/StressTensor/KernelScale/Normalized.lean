module

public import StressTensor.KernelScale.Rectangles
public import UniqueCFT.Lattice.Transfer.Realization
public import UniqueCFT.Lattice.Transfer.RecordSpace
public import UniqueCFT.Entropy.Kosaki.GermRegion
import UniqueCFT.Field.Coupling.DenseUniv
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A bounded, orthogonal residual criterion for moving spin records.
Any bounded cylinder can be centered by its magnetic conditional mean
and rescaled to the unit interval before testing weak limits. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Coupling (exists_cylinder_univ)
open UniqueCFT.Entropy.Kosaki UniqueCFT.Transfer
open scoped Topology RealInnerProductSpace

variable {μ : FieldLaw} {U : Set (Point 2)}

/-- Uniformly bounded readings, with a bound that may depend on the reading. -/
theorem dense_bounded (μ : FieldLaw) :
    Dense {x : Lp ℝ 2 μ.toMeasure | ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ C} := by
  refine Metric.dense_iff.mpr fun b ε hε => ?_
  obtain ⟨n, f, G, C, _, _, hC, v, hv, hd⟩ := exists_cylinder_univ b (half_pos hε)
  refine ⟨v, Metric.mem_ball.mpr ((dist_comm _ _).trans_lt (hd.trans_lt (half_lt_self hε))),
    C, (abs_nonneg _).trans (hC 0), ?_⟩
  filter_upwards [hv] with ω hω
  rw [hω]
  exact hC _

private theorem residual_bound {x : Lp ℝ 2 μ.toMeasure} {C : ℝ} (hC : 0 ≤ C)
    (hx : ∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ C) :
    ∀ᵐ ω ∂μ.toMeasure, |((2 * C + 1)⁻¹ • (x - (space μ U).starProjection x)) ω| ≤ 1 := by
  have hd : 0 < 2 * C + 1 := by positivity
  filter_upwards [hx, projection_bound (U := U) hx,
    Lp.coeFn_smul (2 * C + 1)⁻¹ (x - (space μ U).starProjection x),
    Lp.coeFn_sub x ((space μ U).starProjection x)] with ω h₁ h₂ h₃ h₄
  rw [h₃, Pi.smul_apply, h₄, Pi.sub_apply, smul_eq_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hd), inv_mul_le_iff₀ hd, mul_one]
  exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans (by linarith))

/-- Abstract form for any common ambient realization and any moving
family of orthogonally complemented record spaces. -/
theorem normalized_limit_of_residual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {J : Lp ℝ 2 μ.toMeasure →ₗᵢ[ℝ] H} {Q : ℕ → Submodule ℝ H}
    [∀ n, (Q n).HasOrthogonalProjection] (hr : GermRecovery J (space μ U) Q)
    (h : ∀ x : Lp ℝ 2 μ.toMeasure, (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
      (space μ U).starProjection x = 0 → ∀ k : ℕ → ℕ, StrictMono k →
      ∀ y : Lp ℝ 2 μ.toMeasure,
      (∀ b, Tendsto (fun n => ⟪J b, (Q (k n)).starProjection (J x)⟫) atTop (𝓝 ⟪b, y⟫)) →
      y = 0) : GermLimit J (space μ U) Q := by
  have := field_separable μ
  intro _ _ hu
  refine GermLimit.of_bounds (dense_bounded μ) hr ?_ hu
  rintro x ⟨C, hC, hx⟩ k hk y hy
  let P := space μ U
  let v := P.starProjection x
  let d := (2 * C + 1)⁻¹
  have hd : 0 < d := by unfold d; positivity
  have hv : v ∈ P := P.starProjection_apply_mem x
  have hp : P.starProjection (d • (x - v)) = 0 := by
    rw [map_smul, map_sub, Submodule.starProjection_eq_self_iff.mpr hv,
      show P.starProjection x = v from rfl, sub_self, smul_zero]
  have he : d • (y - v) = 0 := by
    refine h _ (residual_bound hC hx) hp k hk _ ?_
    intro b
    have ht := (tendsto_const_nhds (x := J b)).inner (𝕜 := ℝ) ((hr v hv).comp hk.tendsto_atTop)
    rw [J.inner_map_map] at ht
    simpa only [Function.comp_apply, map_smul, map_sub, real_inner_smul_right, inner_sub_right]
      using ((hy b).sub ht).const_mul d
  have hey : y = v := sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_left hd.ne')
  exact hey.symm ▸ hv

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}

theorem normalized_limit (r : Realization ν p a μ) {A : ℕ → Finset Site}
    (hr : GermRecovery (bulkMap μ) (space μ U) (fun n => spinSpace (r.measure n) (A n)))
    (h : ∀ x : Lp ℝ 2 μ.toMeasure, (∀ᵐ ω ∂μ.toMeasure, |x ω| ≤ 1) →
      (space μ U).starProjection x = 0 → ∀ k : ℕ → ℕ, StrictMono k →
      ∀ y : Lp ℝ 2 μ.toMeasure,
      (∀ b, Tendsto (fun n => ⟪bulkMap μ b,
        (spinSpace (r.measure (k n)) (A (k n))).starProjection (bulkMap μ x)⟫) atTop (𝓝 ⟪b,y⟫)) →
      y = 0) : GermLimit (bulkMap μ) (space μ U) (fun n => spinSpace (r.measure n) (A n)) :=
  normalized_limit_of_residual hr h

end StressTensor.KernelScale
end
