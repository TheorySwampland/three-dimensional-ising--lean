module

public import StressTensor.Affine.Score
import UniqueCFT.Observation.GaussianStein
import UniqueCFT.Conformal.ObservationBoundGaussian

/-! Exact Fourier coefficients of a score in its own report law. A free
phase keeps the cosine and sine responses in a single identity. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Fourier

open Filter MeasureTheory ProbabilityTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Observation.Gaussian
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem sine_average (v : E) (a : ℝ) :
    (∫ y, Real.sin (a + ⟪v, y⟫) ∂stdGaussian E) =
      Real.exp (-‖v‖ ^ 2 / 2) * Real.sin a := by
  simpa only [sub_add_eq_add_sub, Real.cos_sub_pi_div_two] using
    integral_cos_add_inner v (a - Real.pi/2)

theorem stein (v u : E) (a : ℝ) :
    (∫ y, ⟪u, y⟫ * Real.cos (a + ⟪v, y⟫) ∂stdGaussian E) =
      -Real.exp (-‖v‖ ^ 2 / 2) * (Real.sin a * ⟪v,u⟫) := by
  let f := fun y => Real.cos (a + ⟪v, y⟫)
  have hd (y : E) : fderiv ℝ f y = -Real.sin (a + ⟪v, y⟫) • innerSL ℝ v :=
    ((((innerSL ℝ v).hasFDerivAt (x := y)).const_add a).cos).fderiv
  have hb (y : E) : ‖fderiv ℝ f y‖ ≤ ‖v‖ := by
    rw [hd, norm_smul, norm_neg, Real.norm_eq_abs, innerSL_apply_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.abs_sin_le_one _)
  rw [integral_inner_mul_eq_integral_fderiv u f (contDiff_const.add (innerSL ℝ v).contDiff).cos
    (fun _ => Real.abs_cos_le_one _) hb]
  simp only [hd, smul_apply, smul_eq_mul, innerSL_apply_apply,
    integral_mul_const, integral_neg, sine_average]
  ring

theorem score_phase {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (S V : Ω → E)
    (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1) (v : E) (a : ℝ) :
    (∫ y, score p S V y * Real.cos (a + ⟪y,v⟫) ∂reportLaw p S) =
      -Real.exp (-‖v‖ ^ 2 / 2) * ∑ i, p i * (Real.sin (a + ⟪v,S i⟫) * ⟪v,V i⟫) := by
  rw [integral_score_mul p S V hp h1 (fun y => Real.cos (a + ⟪y,v⟫)) (by fun_prop)
    (fun _ => MemLp.of_bound (by fun_prop) 1 (.of_forall fun _ => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (y : E) : a + ⟪y + S i,v⟫ = (a + ⟪v,S i⟫) + ⟪v,y⟫ := by
    rw [real_inner_comm, inner_add_right]
    ring
  simp_rw [he, stein]
  ring

theorem affine_phase (ν : CriticalState) (D : Finset Site) (b : Site → ℝ)
    (u : Site → Point 2) (γ : Site → ℝ) (v : Affine.Space D) (a : ℝ) :
    (∫ y, Affine.score ν D b u γ y * Real.cos (a + ⟪y,v⟫)
      ∂reportLaw (Affine.prior ν D) (Affine.signal D b)) =
      -Real.exp (-‖v‖ ^ 2 / 2) * ∫ σ, Real.sin (a + ⟪v,Affine.rawSignal D b σ⟫) *
        ⟪v,Affine.rawDirection D b u γ σ⟫ ∂ν.val.toMeasure := by
  rw [Affine.integral_signal_direction ν D b u γ (fun x y => Real.sin (a + ⟪v,x⟫) * ⟪v,y⟫)]
  exact score_phase _ _ _ (Affine.prior_nonneg ν D) (Affine.prior_total ν D) v a

end StressTensor.Local.Fourier
end
