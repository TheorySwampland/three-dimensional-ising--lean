module

public import StressTensor.IsingIII.Generation.Anchor.Total

/-! Removing a remote bounded real weight by a vacuum cluster limit.
The left and right matrix entries can be tested against bounded plane
readings, so no extension of the limit by operator norm bounds is needed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Anchor

open MeasureTheory Filter
open UniqueCFT.Entropy.Planar
open scoped InnerProductSpace Topology ComplexConjugate

variable {α : Type*} {m : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
private theorem flip (T : Space m μ →L[ℂ] Space m μ) (hT : star T = T)
    (x y : Space m μ) : ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
  simpa only [← ContinuousLinearMap.star_eq_adjoint, hT] using
    ContinuousLinearMap.adjoint_inner_left T y x

theorem remove_weight {P X : Space m μ →L[ℂ] Space m μ}
    {Z : ℝ → Space m μ →L[ℂ] Space m μ} {w : Space m μ}
    (hX : X ∈ readings m m μ) (hZ : ∀ r, Z r ∈ readings m m μ)
    (hw : w ≠ 0)
    (hlim : ∀ x, Tendsto (fun r => ⟪x, Z r (vacuum m μ)⟫_ℂ) atTop
      (𝓝 (⟪x, vacuum m μ⟫_ℂ * ⟪w, w⟫_ℂ)))
    (hc : ∀ᶠ r in atTop, Commute P (X * Z r)) :
    Commute P X := by
  let Ω := vacuum m μ
  have ht (y : Space m μ) (D) (hD : D ∈ readings m m μ) :
      Tendsto (fun r => ⟪y, (X * Z r) (D Ω)⟫_ℂ) atTop
        (𝓝 (⟪y, X (D Ω)⟫_ℂ * ⟪w, w⟫_ℂ)) := by
    have he (r : ℝ) : (X * Z r) (D Ω) = (X * D) (Z r Ω) := by
      exact congrArg X (DFunLike.congr_fun (readings_commute _ (hZ r) _ hD).eq Ω)
    simp_rw [he]
    simpa only [ContinuousLinearMap.adjoint_inner_left, mul_apply_eq_comp] using
      hlim ((X * D).adjoint y)
  have hx := (readings_selfAdjoint _ hX).star_eq
  have hz (r) : star (X * Z r) = X * Z r := by
    obtain ⟨Y, hY, he⟩ := readings_mul _ hX _ (hZ r)
    rw [he]
    exact (readings_selfAdjoint Y hY).star_eq
  show P * X = X * P
  apply matrix_ext
  intro B hB D hD
  have hl := ht (P.adjoint (B Ω)) D hD
  simp only [ContinuousLinearMap.adjoint_inner_left] at hl
  have hr : Tendsto (fun r => ⟪B Ω, (X * Z r) (P (D Ω))⟫_ℂ) atTop
      (𝓝 (⟪B Ω, X (P (D Ω))⟫_ℂ * ⟪w, w⟫_ℂ)) := by
    have h := (Complex.continuous_conj.tendsto _).comp (ht (P (D Ω)) B hB)
    simp only [Function.comp_def, map_mul, inner_conj_symm, flip X hx] at h
    exact h.congr fun r => flip _ (hz r) _ _
  apply mul_right_cancel₀ (inner_self_ne_zero (𝕜 := ℂ) |>.mpr hw)
  apply tendsto_nhds_unique_of_eventuallyEq hl hr
  filter_upwards [hc] with r h
  exact congrArg (inner ℂ (B Ω)) (DFunLike.congr_fun h.eq (D Ω))

end StressTensor.IsingIII.Generation.Anchor
end
