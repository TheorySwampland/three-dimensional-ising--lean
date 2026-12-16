module

public import UniqueCFT.Conformal.Deformation.PatchJacobian
public import UniqueCFT.Conformal.Probe.Tensor
import Mathlib.Tactic.Ring

/-! Transport a finite matrix of signal inner products to the patch
coordinates. All assumptions on the original profile representatives
are almost everywhere for the doubly restricted measure. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Deformation

open QFTInfra.Foundation Set Metric MeasureTheory Filter

variable {r w : ℝ} {x₀ : Point 2} {T : Set (Point 2)} {ρ : Measure (Point 2)}
    {F I J : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {ξ : I → Point 2 → ℝ} {η : J → Point 2 → ℝ}
    {ξ' : I → Point 2 → ℝ} {η' : J → Point 2 → ℝ} {A : I → F} {B : J → F}

private theorem jacobian_half_mul (hr : 0 < r) (T : Set (Point 2))
    (f g : Point 2 → ℝ) (y : Point 2) :
    r ^ 3 * T.indicator (fun x => f x * g x) y =
      (r ^ (3/2 : ℝ) * T.indicator f y) * (r ^ (3/2 : ℝ) * T.indicator g y) := by
  by_cases hy : y ∈ T
  · have he : r ^ (3/2 : ℝ) * r ^ (3/2 : ℝ) = r ^ 3 := by
      rw [← Real.rpow_add hr, show (3 / 2 + 3 / 2 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast]
    rw [indicator_of_mem hy, indicator_of_mem hy, indicator_of_mem hy, ← he]
    ring
  · simp [hy]

theorem patch_pairing (hr : 0 < r) (hT : MeasurableSet T) (hρ : ρ = volume.restrict T)
    (L : F →ₗᵢ[ℝ] Lp ℝ 2 (ρ.restrict (ball x₀ (2 * w))))
    (hξ : ∀ i, ⇑(L (A i)) =ᵐ[ρ.restrict (ball x₀ (2 * w))] ξ i)
    (hη : ∀ j, ⇑(L (B j)) =ᵐ[ρ.restrict (ball x₀ (2 * w))] η j)
    (heξ : ∀ i x, r ^ (3/2 : ℝ) * T.indicator (ξ i) (x₀ + r • x) = ξ' i x)
    (heη : ∀ j x, r ^ (3/2 : ℝ) * T.indicator (η j) (x₀ + r • x) = η' j x) :
    Probe.Pairing (volume.restrict (patchRegion w r)) A B ξ' η' := by
  have he (i : I) (j : J) :
      Integrable (fun x => ξ' i x * η' j x) (volume.restrict (patchRegion w r)) ∧
      (∫ x in patchRegion w r, ξ' i x * η' j x) = inner ℝ (A i) (B j) := by
    have hfg : Integrable (fun x => ξ i x * η j x) (ρ.restrict (ball x₀ (2 * w))) :=
      ((Lp.memLp (L (A i))).ae_eq (hξ i)).integrable_mul ((Lp.memLp (L (B j))).ae_eq (hη j))
    have h := patch_integral_scaled hr hT hρ hfg
    simp only [jacobian_half_mul hr, heξ, heη] at h
    refine ⟨h.1, h.2.trans ?_⟩
    rw [← L.inner_map_map, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [hξ i, hη j] with x hx hy
    rw [Real.inner_apply, hx, hy]
  exact ⟨fun i j => (he i j).1, fun i j => (he i j).2⟩

end UniqueCFT.Observation.Deformation
end
