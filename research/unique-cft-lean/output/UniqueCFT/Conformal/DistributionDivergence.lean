module

public import UniqueCFT.Conformal.DistributionTest
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! The infinitesimal special conformal field has divergence six times
the sum of insertion times in dimension three. We integrate its derivative
component by component on the joint configuration space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- Joint velocity for the time-axis special conformal transformation. -/
def timeWardVelocity (x : Config 2 n) : Config 2 n :=
  fun i => wardVector (Pi.single 0 1) (x i)

/-- The one-point velocity is polynomial. -/
theorem contDiff_timeWardVector :
    ContDiff ℝ ∞ (wardVector (Pi.single 0 1)) := by
  unfold wardVector sqLength dotProduct
  apply ContDiff.sub
  · exact (contDiff_const.mul (ContDiff.sum fun j _ =>
      contDiff_const.mul (contDiff_apply ℝ _ j))).smul contDiff_id
  · exact (ContDiff.sum fun j _ =>
      (contDiff_apply ℝ _ j).mul (contDiff_apply ℝ _ j)).smul contDiff_const

theorem contDiff_timeWardVelocity :
    ContDiff ℝ ∞ (timeWardVelocity (n := n)) :=
  contDiff_pi.mpr fun i => contDiff_timeWardVector.comp (contDiff_apply ℝ _ i)

private def basis (i : Fin n) (j : Fin 3) : Config 2 n :=
  Pi.single i (Pi.single j 1)

private def component (i : Fin n) (j : Fin 3) (x : Config 2 n) : ℝ :=
  timeWardVelocity x i j

private theorem component_smooth (i : Fin n) (j : Fin 3) :
    ContDiff ℝ ∞ (component i j) :=
  (contDiff_apply_apply ℝ i j).comp contDiff_timeWardVelocity

/-- Each of the three diagonal entries of the velocity derivative equals
twice the insertion time, including the time entry. -/
private theorem component_diagonal (x : Config 2 n) (i : Fin n) (j : Fin 3) :
    fderiv ℝ (component i j) x (basis i j) = 2 * x i 0 := by
  let γ := fun t : ℝ => x + t • basis i j
  have hγ : HasDerivAt γ (basis i j) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (basis i j)).const_add x
  have hx : γ 0 = x := by simp [γ]
  have hc := (component_smooth i j).differentiable (by simp) (γ 0)
  have hder := hc.hasFDerivAt.comp_hasDerivAt 0 hγ
  rw [hx] at hder
  apply hder.unique
  have ht := hasDerivAt_id' (0 : ℝ)
  fin_cases j
  · change HasDerivAt (component i 0 ∘ γ) _ _
    have he : component i 0 ∘ γ = fun t =>
        (x i 0 + t) * (x i 0 + t) - (x i 1 * x i 1 + x i 2 * x i 2) := by
      funext t
      simp [component, γ, basis, timeWardVelocity, wardVector, sqLength, dotProduct,
        Fin.sum_univ_succ]
      ring
    rw [he]
    apply (((ht.const_add (x i 0)).mul (ht.const_add (x i 0))).sub_const _).congr_deriv
    ring
  · change HasDerivAt (component i 1 ∘ γ) _ _
    have he : component i 1 ∘ γ = fun t => 2 * x i 0 * (x i 1 + t) := by
      funext t
      simp [component, γ, basis, timeWardVelocity, wardVector, dotProduct, Fin.sum_univ_succ, mul_add]
    rw [he]
    simpa using (ht.const_add (x i 1)).const_mul (2 * x i 0)
  · change HasDerivAt (component i 2 ∘ γ) _ _
    have he : component i 2 ∘ γ = fun t => 2 * x i 0 * (x i 2 + t) := by
      funext t
      simp [component, γ, basis, timeWardVelocity, wardVector, dotProduct, Fin.sum_univ_succ, mul_add]
    rw [he]
    simpa using (ht.const_add (x i 2)).const_mul (2 * x i 0)

private theorem velocity_decomposition (x : Config 2 n) :
    (∑ i, ∑ j, component i j x • basis i j) = timeWardVelocity x := by
  funext i j
  simp only [basis, ← Pi.single_smul, smul_eq_mul, mul_one, Finset.sum_apply]
  simp [Pi.single_apply, component, ite_apply]

variable {H : Config 2 n → ℝ}

private theorem integrable_component (hs : ContDiff ℝ 1 H) (hc : HasCompactSupport H)
    (i : Fin n) (j : Fin 3) :
    Integrable (fun x => component i j x * fderiv ℝ H x (basis i j)) volume :=
  ((component_smooth i j).continuous.mul
    ((hs.continuous_fderiv one_ne_zero).clm_apply continuous_const)).integrable_of_hasCompactSupport
      (hc.fderiv_apply ℝ (basis i j)).mul_left

private theorem component_integral (hs : ContDiff ℝ 1 H) (hc : HasCompactSupport H)
    (i : Fin n) (j : Fin 3) :
    (∫ x, component i j x * fderiv ℝ H x (basis i j)) =
      -(∫ x, 2 * x i 0 * H x) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hw := component_smooth i j
  have hd : Integrable (fun x => fderiv ℝ (component i j) x (basis i j) * H x) volume :=
    (((hw.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  rw [integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hd (integrable_component hs hc i j)
    ((hw.continuous.mul hs.continuous).integrable_of_hasCompactSupport hc.mul_left)
    (fun x _ => hw.differentiable (by simp) x) (fun x _ => hs.differentiable one_ne_zero x)]
  simp_rw [component_diagonal]

/-- Integrability of the directional derivative against the joint velocity. -/
theorem integrable_ward_derivative (hs : ContDiff ℝ 1 H) (hc : HasCompactSupport H) :
    Integrable (fun x => fderiv ℝ H x (timeWardVelocity x)) volume := by
  refine ((hs.continuous_fderiv one_ne_zero).clm_apply
    contDiff_timeWardVelocity.continuous).integrable_of_hasCompactSupport ?_
  apply (hc.fderiv ℝ).mono'
  intro x hx
  apply subset_tsupport
  exact fun h => hx (by simp [h])

/-- Integration by parts for the time special conformal velocity. -/
theorem integral_ward_derivative (hs : ContDiff ℝ 1 H) (hc : HasCompactSupport H) :
    (∫ x, fderiv ℝ H x (timeWardVelocity x)) = -(∫ x, (6 * ∑ i, x i 0) * H x) := by
  have he (x : Config 2 n) : fderiv ℝ H x (timeWardVelocity x) =
      ∑ i, ∑ j, component i j x * fderiv ℝ H x (basis i j) := by
    rw [← velocity_decomposition x]
    simp only [map_sum, map_smul, smul_eq_mul]
  have hi (i : Fin n) : Integrable (fun x => 2 * x i 0 * H x) volume :=
    ((continuous_const.mul (contDiff_apply_apply ℝ (E := ℝ) (n := 1) i (0 : Fin 3)).continuous).mul
      hs.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hd (x : Config 2 n) : (6 * ∑ i, x i 0) * H x =
      ∑ i, ∑ _ : Fin 3, 2 * x i 0 * H x := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp_rw [he, hd]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ =>
      integrable_component hs hc i j),
    integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun _ _ => hi i)]
  simp_rw [integral_finsetSum _ (fun j _ => integrable_component hs hc _ j),
    component_integral hs hc, integral_finsetSum _ (fun _ _ => hi _), Finset.sum_neg_distrib]

end UniqueCFT
end
