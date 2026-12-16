module

public import UniqueCFT.Field.PlaneRemoval
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Approximation of bounded continuous cylinders with all coordinates
supported away from the time-zero plane. Each reading keeps its own
support constraint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory PlaneRemoval
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- Choose the plane-avoiding approximants for a single coordinate so
the field evaluations also converge almost surely. -/
theorem exists_plane_removal_ae (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ g : ℕ → RealTest, (∀ n, HasCompactSupport ⇑(g n) ∧ tsupport ⇑(g n) ⊆ tsupport ⇑f ∧
      ∀ x ∈ tsupport ⇑(g n), x 0 ≠ 0) ∧
      ∀ᵐ σ ∂μ.toMeasure, Tendsto (fun n => σ (g n)) atTop (𝓝 (σ f)) := by
  obtain ⟨g, hg, ht⟩ := exists_plane_removal hμ f hf
  let E (n : ℕ) (σ : TemperedField) := (σ (g n) - σ f) ^ 2
  have hi (n : ℕ) : Integrable (E n) μ.toMeasure := by
    simpa only [map_sub, E] using square_integrable hμ (g n - f)
  have hn (n : ℕ) (σ : TemperedField) : 0 ≤ E n σ := sq_nonneg _
  have he := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at he
  have hm : TendstoInMeasure μ.toMeasure E atTop 0 := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p := 1) one_ne_zero
    refine he.congr fun n => ?_
    rw [sub_zero, eLpNorm_one_eq_lintegral_eNorm (hi n).aestronglyMeasurable]
    change ENNReal.ofReal (∫ σ, E n σ ∂μ.toMeasure) = _
    rw [ofReal_integral_eq_lintegral_ofReal (hi n) (.of_forall (hn n))]
    exact lintegral_congr fun σ => (Real.eNorm_of_nonneg (hn n σ)).symm
  obtain ⟨φ, _, hφ⟩ := hm.exists_seq_tendsto_ae
  refine ⟨g ∘ φ, fun n => hg _, ?_⟩
  filter_upwards [hφ] with σ hσ
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [E, Function.comp_apply, Pi.zero_apply, Real.sqrt_zero,
    Real.sqrt_sq_eq_abs, Real.dist_eq] using hσ.sqrt

/-- The outer bounded continuous function and the number of coordinates
remain unchanged when the time-zero plane is removed. -/
theorem exists_plane_removal_cylinder (hμ : IsSubsequentialScalingLimit ν p a μ)
    {n : ℕ} (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (G : (Fin n → ℝ) → ℝ) (hG : Continuous G) {C ε : ℝ}
    (hC : ∀ x, |G x| ≤ C) (hε : 0 < ε) :
    ∃ g : Fin n → RealTest, (∀ i, HasCompactSupport ⇑(g i) ∧
      tsupport ⇑(g i) ⊆ tsupport ⇑(f i) ∧ ∀ x ∈ tsupport ⇑(g i), x 0 ≠ 0) ∧
      (∫ σ, (G (fun i => σ (g i)) - G (fun i => σ (f i))) ^ 2 ∂μ.toMeasure) ≤ ε ^ 2 := by
  choose g hg ht using fun i => exists_plane_removal_ae hμ (f i) (hf i)
  let F (j : ℕ) (σ : TemperedField) := G (fun i => σ (g i j))
  let A (σ : TemperedField) := G (fun i => σ (f i))
  have hc (j : ℕ) : Continuous (F j) :=
    hG.comp (continuous_pi fun _ => continuous_eval_const _)
  have ha : Continuous A := hG.comp (continuous_pi fun _ => continuous_eval_const _)
  have hu : Tendsto (fun j => ∫ σ, (F j σ - A σ) ^ 2 ∂μ.toMeasure) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ := μ.toMeasure)
      (F := fun j σ => (F j σ - A σ) ^ 2) (f := fun _ => (0 : ℝ)) (fun _ => (C + C) ^ 2)
      (fun j => (((hc j).sub ha).pow 2).aestronglyMeasurable) (integrable_const _)
    rw [integral_zero] at h
    apply h
    · intro j
      refine Eventually.of_forall fun σ => ?_
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply sq_le_sq.mpr
      exact (abs_sub _ _).trans ((add_le_add (hC _) (hC _)).trans (le_abs_self _))
    · filter_upwards [ae_all_iff.mpr ht] with σ hσ
      have h' : Tendsto (fun j => F j σ) atTop (𝓝 (A σ)) :=
        (hG.tendsto _).comp (tendsto_pi_nhds.mpr hσ)
      simpa using (h'.sub_const (A σ)).pow 2
  obtain ⟨j, hj⟩ := (hu.eventually_le_const (sq_pos_of_pos hε)).exists
  exact ⟨fun i => g i j, fun i => hg i j, hj⟩

end UniqueCFT
end
