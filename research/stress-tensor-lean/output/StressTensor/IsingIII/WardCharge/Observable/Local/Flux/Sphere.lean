module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Gauss
import StressTensor.IsingIII.WardCharge.Surface.Boundary
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Replace a smooth cutoff by a physical sphere. Two nested cutoffs
localize the current to a globally C¹ field that agrees with the negative
current on the boundary, with no regularity required at an insertion. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open Surface.Ball (interiorSet interior_open closure_compact frontier_eq point_range)

variable {P : Set (Point 2)} {J : Current} {χ ψ : RealTest} {u : Point 2}
variable {r : ℝ}

private theorem sphere_of_nested (hJ : regular P J) (o : Point 2) (hr : 0 < r)
    (hχ : HasCompactSupport ⇑χ) (hψ : HasCompactSupport ⇑ψ)
    (hs : tsupport ⇑χ ⊆ interiorSet o r)
    (ho : ∀ u ∈ closure (interiorSet o r), (ψ : Point 2 → ℝ) =ᶠ[𝓝 u] fun _ => 1)
    (he : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] (ψ : Point 2 → ℝ)) :
    sphereCharge J o r = charge J χ := by
  let F : Current := fun x => (χ - ψ) x • J x
  have hz (p) (hp : p ∈ P) :
      ((χ - ψ : RealTest) : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [he p hp] with x hx
    change χ x - ψ x = 0
    rw [hx, sub_self]
  have hF : ContDiff ℝ 1 F := localized_smooth hJ ((χ - ψ).smooth 1) hz
  have hc : HasCompactSupport F := (hχ.sub hψ).smul_right
  have hdiv : (∫ u in interiorSet o r, divField F u) = charge J χ := by
    have hd : divField F = density J (χ - ψ) := (density_eq_div hJ hz).symm
    rw [hd, charge]
    refine Eq.trans (setIntegral_congr_fun (interior_open o r).measurableSet
      (g := density J χ) ?_) ?_
    · intro u hu
      rw [density_sub, density_zero J (ho u (subset_closure hu)), sub_zero]
    · apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro u hu
      exact density_zero J (c := 0)
        (notMem_tsupport_iff_eventuallyEq.mp fun h => hu (hs h))
  have hb (w : Surface.Direction) : sphereFlux F o r w = -sphereFlux J o r w := by
    have hu : Surface.point o r w ∈ frontier (interiorSet o r) :=
      (point_range o hr) ▸ Set.mem_range_self w
    rw [(interior_open o r).frontier_eq] at hu
    have h₀ : χ (Surface.point o r w) = 0 :=
      image_eq_zero_of_notMem_tsupport (fun h => hu.2 (hs h))
    have heq : F (Surface.point o r w) = -J (Surface.point o r w) := by
      simp [F, h₀, (ho _ hu.1).eq_of_nhds]
    simp only [sphereFlux, flux, heq, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
  rw [← hdiv, ball_gauss o hr hF hc, sphereCharge]
  simp only [hb, integral_neg, smul_neg, neg_smul]

/-- The negative outward flux equals the smooth charge for any cutoff
with the prescribed constant values at the enclosed and exterior points. -/
theorem sphere_charge (hJ : regular P J) (hp : P.Finite) (o : Point 2) (hr : 0 < r)
    (hs : ∀ p ∈ P, radius (p - o) ≠ r) (hc : HasCompactSupport ⇑χ)
    (hχ : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => Surface.inside o r p) :
    Integrable (sphereFlux J o r) Surface.area ∧ sphereCharge J o r = charge J χ := by
  have ha : ∀ p ∈ P, p ∉ frontier (interiorSet o r) := by
    rw [frontier_eq o hr]
    exact hs
  refine ⟨sphereFlux_integrable o r (fun w =>
    (hJ _ (fun hw => hs _ hw (Surface.point_radius o hr w))).1.continuousAt), ?_⟩
  obtain ⟨η, ψ, hη, hψ, hsub, hout, he⟩ :=
    Surface.boundary_cutoff (interior_open o r) (closure_compact o hr) hp ha
  have h₁ (p) (hp' : p ∈ P) :
      (η : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => Surface.inside o r p := by
    have hval : (interiorSet o r).indicator (fun _ => (1 : ℝ)) p = Surface.inside o r p := by
      by_cases h : radius (p - o) < r
      · rw [Set.indicator_of_mem (show p ∈ interiorSet o r from h), Surface.inside, ite_eq_left h]
      · rw [Set.indicator_of_notMem (show p ∉ interiorSet o r from h), Surface.inside, ite_eq_right h]
    rw [← hval]
    exact (he p hp').1
  exact (sphere_of_nested hJ o hr hη hψ hsub hout
    (fun p h => (he p h).1.trans (he p h).2.symm)).trans
      (charge_congr hJ hη hc (fun p h => ⟨_, h₁ p h⟩)
        (fun p h => (h₁ p h).trans (hχ p h).symm))

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
