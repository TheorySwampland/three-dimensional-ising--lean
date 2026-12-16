module

public import UniqueCFT.Lattice.Signed.Window
import UniqueCFT.Field.Coupling.Magnetic
import UniqueCFT.Field.MomentDeterminationMesh
import NonzeroQFT.MomentWeighted
import IsingI.Moments

/-! Uniform exponential cost of a positive compact window. The lattice
pairing estimate is applied at each mesh, and the same variance bound
works along the entire sequence of reciprocal integer meshes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter MeasureTheory
open scoped Topology

variable (ν : CriticalState) (p : NormalizationTest) {f : RealTest} {l r : ℝ}

theorem window_cosh_le (hf : Mixing.WindowTest l r f) {a : ℝ} (ha : 0 < a) :
    (∫ σ, Real.cosh (normalizedMagnetization ν p a σ f) ∂ν.val.toMeasure) ≤
      Real.exp ((∫ X : TemperedField, (X f)^2 ∂(normalizedFieldLaw ν p a).toMeasure) / 2) := by
  have hm := mixed_moments_constant ν p ha
  have hw := wick_moment_bound_of_convergence (ν := ν) hm (fun _ => ha) hf.1
    (f := f) (fun x => (abs_of_nonneg (hf.2.1 x)).le)
  have hi (j : ℕ) : Integrable (fun X : TemperedField => (X f)^(2*j))
      (normalizedFieldLaw ν p a).toMeasure := by
    simpa only [Fin.prod_const] using (hm (2*j) (fun _ => f)).1
  have he : (∫ X : TemperedField, Real.cosh (X f) ∂(normalizedFieldLaw ν p a).toMeasure) =
      ∫ σ, Real.cosh (normalizedMagnetization ν p a σ f) ∂ν.val.toMeasure := by
    rw [normalizedFieldLaw,ProbabilityMeasure.toMeasure_map]
    exact integral_map (Coupling.normalized_measurable ν p ha).aemeasurable
      (Real.continuous_cosh.comp (continuous_eval_const f)).measurable.aestronglyMeasurable
  rw [← he]
  refine hasSum_le hw.coefficient_le (hw.hasSum_cosh hi) ?_
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp _

/-- The constant does not depend on the mesh index or any surrounding
finite-volume approximation. -/
theorem window_cosh_all (hf : Mixing.WindowTest l r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (∫ σ, Real.cosh (normalizedMagnetization ν p (n:ℝ)⁻¹ σ f) ∂ν.val.toMeasure) ≤ C := by
  let a (j : ℕ) := ((↑(j+1:ℕ)):ℝ)⁻¹
  have ha : IsVanishingMesh a := by
    refine ⟨fun j => by unfold a; positivity,?_⟩
    simpa only [a,Nat.cast_succ,one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨V,hV⟩ := (IsingI.weighted_growth ν p ha).uniformProbeMomentBounds ha.1 1 (fun _ => f)
  refine ⟨Real.exp (V/2),Real.exp_pos _,?_⟩
  intro n hn
  cases n with
  | zero => exact False.elim (Nat.lt_irrefl _ hn)
  | succ j =>
    apply (window_cosh_le ν p hf (ha.1 j)).trans
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by norm_num)
    simpa only [Fin.prod_const,pow_one] using! (hV j).2

theorem window_cosh (hf : Mixing.WindowTest l r f) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∫ σ, Real.cosh (normalizedMagnetization ν p (n:ℝ)⁻¹ σ f) ∂ν.val.toMeasure) ≤ C := by
  obtain ⟨C,hC,h⟩ := window_cosh_all ν p hf
  exact ⟨C,hC,(eventually_gt_atTop 0).mono h⟩

end UniqueCFT.Fusion
end
