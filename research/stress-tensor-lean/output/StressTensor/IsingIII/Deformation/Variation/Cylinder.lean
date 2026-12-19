module

public import StressTensor.IsingIII.Deformation.Variation.Cylinder.Finite
public import StressTensor.IsingIII.Deformation.Variation.Cylinder.Smooth

/-! A single bounded smooth cylinder distinguishes mutually singular
product laws, without a countability restriction on the index type. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation.Variation

open MeasureTheory
open scoped ContDiff

/-- The test reads finitely many coordinates and has a smooth compactly
supported profile. Its expectation gap exceeds one half. -/
theorem exists_cylinder {Ω I : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → I → ℝ} (hX : Measurable X) (hY : Measurable Y)
    (hs : (P.map X).MutuallySingular (P.map Y)) :
    ∃ (n : ℕ) (a : Fin n → I) (G : (Fin n → ℝ) → ℝ),
      ContDiff ℝ ∞ G ∧ HasCompactSupport G ∧ (∀ z, |G z| ≤ 1) ∧
      (1 : ℝ) / 2 < |(∫ ψ, G (fun i => Y ψ (a i)) ∂P) -
        (∫ ψ, G (fun i => X ψ (a i)) ∂P)| := by
  obtain ⟨n,a,S,hS,hx,hy⟩ := exists_finite_gap hs
  let π (x : I → ℝ) (i : Fin n) := x (a i)
  have hπ : Measurable π := Measurable.of_eval fun i => measurable_pi_apply (a i)
  have hm (Z : Ω → I → ℝ) (hZ : Measurable Z) :
      (P.map (π ∘ Z)).real S = (P.map Z).real {x | (fun i => x (a i)) ∈ S} :=
    (map_measureReal_apply (μ := P) (hπ.comp hZ) hS).trans
      (map_measureReal_apply (μ := P) hZ (hS.preimage hπ)).symm
  rw [← hm X hX] at hx
  rw [← hm Y hY] at hy
  obtain ⟨G,hG,hc,hb,hgap⟩ := exists_smooth_gap hS hx hy
  rw [integral_map (hπ.comp hY).aemeasurable hG.continuous.aestronglyMeasurable,
    integral_map (hπ.comp hX).aemeasurable hG.continuous.aestronglyMeasurable] at hgap
  exact ⟨n,a,G,hG,hc,hb,hgap.trans_le (le_abs_self _)⟩

end StressTensor.IsingIII.Deformation.Variation
