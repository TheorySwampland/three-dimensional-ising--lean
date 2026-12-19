module

public import StressTensor.IsingIII.WardCharge.Variation
import UniqueCFT.Conformal.Flow
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transpose all compact magnetic fluxes on the full configuration space.
Only the restriction of the magnetic kernel to distinct points is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff

open UniqueCFT (wardProduct integral_wardProduct contDiff_wardProduct
  hasCompactSupport_wardProduct isOpen_distinct_config)

variable {m : ℕ} {μ : FieldLaw} {K : CorrelationKernel} {f : Fin m → RealTest}

/-- Infinitesimal action of a velocity on a magnetic correlation function. -/
def action (Δ : ℝ) (v : Fin 3 → RealTest) (S : Config 2 m → ℝ) (y : Config 2 m) : ℝ :=
  fderiv ℝ S y (motion v y) + (Δ / 3 * ∑ i, divergence v (y i)) * S y

theorem magnetic_smooth (hK : RepresentsSeparatedMoments μ K)
    {y : Config 2 m} (hy : Function.Injective y) : ContDiffAt ℝ ∞ (K m) y :=
  (hK.choose_spec.2 m).1.contDiffAt ((isOpen_distinct_config m).mem_nhds hy)

theorem action_continuousAt (hK : RepresentsSeparatedMoments μ K)
    (Δ : ℝ) (v : Fin 3 → RealTest) {y : Config 2 m} (hy : Function.Injective y) :
    ContinuousAt (action Δ v (K m)) y := by
  have hs := magnetic_smooth hK hy
  have hv : Continuous (motion (m := m) v) :=
    continuous_pi fun i => continuous_pi fun j => (v j).continuous.comp (continuous_apply i)
  have hd : Continuous (fun z : Config 2 m => ∑ i, divergence v (z i)) :=
    continuous_finsetSum _ fun i _ => (divergence v).continuous.comp (continuous_apply i)
  exact ((hs.continuousAt_fderiv (by simp)).clm_apply hv.continuousAt).add
    ((continuousAt_const.mul hd.continuousAt).mul hs.continuousAt)

theorem integrable_weighted {F G : Config 2 m → ℝ}
    (hG : Continuous G) (hc : HasCompactSupport G)
    (hF : ∀ y ∈ tsupport G, ContinuousAt F y) :
    Integrable (fun y => F y * G y) volume :=
  (continuous_of_tsupport fun y hy =>
    (hF y (tsupport_mul_subset_right hy)).mul hG.continuousAt).integrable_of_hasCompactSupport
      hc.mul_left

private theorem transpose_flux (hK : RepresentsSeparatedMoments μ K) (hf : IsCompactFamily f)
    (ht : ∀ y ∈ tsupport (wardProduct f), Function.Injective y)
    (v : Fin 3 → RealTest) (i : Fin m) (j : Fin 3) :
    let F := flux v f i j
    let d := direction i j
    Integrable (fun y => K m y * fderiv ℝ F y d) volume ∧
    Integrable (fun y => fderiv ℝ (K m) y d * F y) volume ∧
    (∫ y, K m y * fderiv ℝ F y d) = -(∫ y, fderiv ℝ (K m) y d * F y) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 m)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin m => (volume : Measure (Point 2)))
  let F := flux v f i j
  let d := direction i j
  have hF : ContDiff ℝ ∞ F := flux_smooth v f i j
  have hc : HasCompactSupport F := (hasCompactSupport_wardProduct hf).mul_left
  have hs (y) (hy : y ∈ tsupport F) := magnetic_smooth hK (ht y (flux_support v f i j hy))
  have hsub : tsupport (fun y => fderiv ℝ F y d) ⊆ tsupport F := by
    refine closure_minimal ?_ (isClosed_tsupport _)
    intro y hy
    by_contra hn
    exact hy (by simp only [fderiv_of_notMem_tsupport ℝ hn, zero_apply])
  have hi : Integrable (fun y => K m y * fderiv ℝ F y d) volume :=
    integrable_weighted ((hF.continuous_fderiv (by simp)).clm_apply continuous_const)
      (hc.fderiv_apply ℝ d) fun y hy => (hs y (hsub hy)).continuousAt
  have hj : Integrable (fun y => fderiv ℝ (K m) y d * F y) volume :=
    integrable_weighted hF.continuous hc fun y hy =>
      ((hs y hy).continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  exact ⟨hi, hj, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hj hi
    (integrable_weighted hF.continuous hc fun y hy => (hs y hy).continuousAt)
    (fun y hy => (hs y hy).differentiableAt (by simp)) (fun y _ => hF.differentiable (by simp) y)⟩

private def slotAction (Δ : ℝ) (v : Fin 3 → RealTest) (S : Config 2 m → ℝ)
    (f : Fin m → RealTest) (i : Fin m) (y : Config 2 m) : ℝ :=
  (∑ j, fderiv ℝ S y (direction i j) * flux v f i j y) +
    S y * (Δ / 3 * divergence v (y i) * wardProduct f y)

private theorem transpose_slot (hK : RepresentsSeparatedMoments μ K) (hf : IsCompactFamily f)
    (ht : ∀ y ∈ tsupport (wardProduct f), Function.Injective y)
    (Δ : ℝ) (v : Fin 3 → RealTest) (i : Fin m) :
    Integrable (slotAction Δ v (K m) f i) volume ∧
      (∫ y, slotAction Δ v (K m) f i y) =
        mixedMoment μ (Function.update f i (wardTest Δ v (f i))) := by
  have hc := hasCompactSupport_wardProduct hf
  have hsub := variation_support Δ v f i
  have hm := (integral_wardProduct hK
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) hsub) fun y hy => ht y (hsub hy)).2
  have hF := transpose_flux hK hf ht v i
  have hG : Integrable (fun y => K m y * (Δ / 3 * divergence v (y i) * wardProduct f y)) volume :=
    integrable_weighted
      ((continuous_const.mul ((divergence v).continuous.comp (continuous_apply i))).mul
        (contDiff_wardProduct f).continuous) hc.mul_left fun y hy =>
      (magnetic_smooth hK (ht y (tsupport_mul_subset_right hy))).continuousAt
  have h₁ := integrable_finsetSum Finset.univ fun j _ => (hF j).1
  have h₂ := integrable_finsetSum Finset.univ fun j _ => (hF j).2.1
  refine ⟨h₂.add hG, ?_⟩
  rw [← hm]
  simp only [slotAction, product_variation, mul_add, mul_neg, Finset.mul_sum]
  rw [integral_add h₂ hG, integral_add (f := fun y => -(∑ j, K m y * fderiv ℝ (flux v f i j) y (direction i j)))
      h₁.neg hG, integral_neg,
    integral_finsetSum _ (fun j _ => (hF j).1), integral_finsetSum _ (fun j _ => (hF j).2.1)]
  simp_rw [fun j => (hF j).2.2, Finset.sum_neg_distrib, neg_neg]

private theorem sum_slotAction (Δ : ℝ) (v : Fin 3 → RealTest) (S : Config 2 m → ℝ)
    (f : Fin m → RealTest) (y : Config 2 m) :
    action Δ v S y * wardProduct f y = ∑ i, slotAction Δ v S f i y := by
  rw [action, motion_eq_sum]
  simp only [map_sum, map_smul, smul_eq_mul, add_mul, Finset.sum_mul, Finset.mul_sum,
    slotAction, flux, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

/-- Ward's sum of varied moments on disjoint magnetic windows, with all
derivatives transferred to the smooth separated kernel. -/
theorem integral_action (hK : RepresentsSeparatedMoments μ K) (hf : IsCompactFamily f)
    (ht : ∀ y ∈ tsupport (wardProduct f), Function.Injective y)
    (Δ : ℝ) (v : Fin 3 → RealTest) :
    Integrable (fun y => action Δ v (K m) y * wardProduct f y) volume ∧
      (∫ y, action Δ v (K m) y * wardProduct f y) =
        ∑ i, mixedMoment μ (Function.update f i (wardTest Δ v (f i))) := by
  have h := transpose_slot hK hf ht Δ v
  simp_rw [sum_slotAction]
  refine ⟨integrable_finsetSum _ fun i _ => (h i).1, ?_⟩
  rw [integral_finsetSum _ fun i _ => (h i).1]
  exact Finset.sum_congr rfl fun i _ => (h i).2

end StressTensor.IsingIII.WardCharge
end
