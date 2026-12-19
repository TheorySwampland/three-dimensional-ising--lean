module

public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition.GaussRegion
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Congruence
import StressTensor.IsingIII.WardCharge.Surface.Boundary
import StressTensor.IsingIII.WardCharge.Surface.Normal
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! The ordinary Gauss law of the region first extends to a compact
complex current. Subtracting two nested cutoffs removes every possible
singularity before applying this law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Flux

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology ContDiff
open ConformalCharge.Surface.Region (IsGaussRegion)

variable {O P : Set (Point 2)} {S : Measure (Point 2)} {N : Point 2 → Point 2}
    {J : Current} {χ : RealTest}

/-- A real linear reading converts both the complex divergence and the
normal trace to the corresponding readings of one real vector field. -/
private theorem gauss_reading (hO : IsGaussRegion O S N)
    (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J) (L : ℂ →L[ℝ] ℝ) :
    Integrable (fun u => L (flux J u (N u))) S ∧
      (∫ u in O, L (divField J u)) = ∫ u, L (flux J u (N u)) ∂S := by
  let F : Point 2 → Point 2 := fun u i => L (J u i)
  have hF : ContDiff ℝ 1 F := contDiff_pi.mpr fun i => L.contDiff.comp (contDiff_pi.mp hJ i)
  have hcomp : HasCompactSupport F := by
    refine hc.mono' fun u hu => ?_
    by_contra hn
    exact hu (by ext i; simp [F, image_eq_zero_of_notMem_tsupport hn])
  have hd (u) : Surface.divField F u = L (divField J u) := by
    unfold Surface.divField divField
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi := ((contDiff_pi.mp hJ i).differentiable one_ne_zero u).hasFDerivAt
    change fderiv ℝ (L ∘ fun x => J x i) u (Pi.single i 1) = _
    rw [(L.hasFDerivAt.comp u hi).fderiv, ContinuousLinearMap.comp_apply]
  have hf (u) : F u ⬝ᵥ N u = L (flux J u (N u)) := by
    simp only [F, dotProduct, flux, map_sum, ← Complex.real_smul, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have h : Surface.IsGaussRegion O S N :=
    ⟨hO.isOpen, hO.compact, hO.finite, hO.boundary, hO.measurable, hO.unit, hO.gauss⟩
  simp_rw [← hd, ← hf]
  exact ⟨h.normal_integrable hF.continuous, h.gauss F hF hcomp⟩

theorem region_gauss (hO : IsGaussRegion O S N)
    (hJ : ContDiff ℝ 1 J) (hc : HasCompactSupport J) :
    Integrable (fun u => flux J u (N u)) S ∧
      (∫ u in O, divField J u) = ∫ u, flux J u (N u) ∂S := by
  have h := gauss_reading hO hJ hc
  have hi : Integrable (fun u => flux J u (N u)) S :=
    Integrable.re_im_iff.mp ⟨(h Complex.reCLM).1, (h Complex.imCLM).1⟩
  have hd : IntegrableOn (divField J) O volume := (div_integrable hJ hc).integrableOn
  have he (L : ℂ →L[ℝ] ℝ) :
      L (∫ u in O, divField J u) = L (∫ u, flux J u (N u) ∂S) := by
    rw [← L.integral_comp_comm hd, ← L.integral_comp_comm hi]
    exact (h L).2
  exact ⟨hi, Complex.ext (he Complex.reCLM) (he Complex.imCLM)⟩

/-- Any compact smooth cutoff agreeing with the region indicator near
each insertion reads the negative outward flux. -/
theorem region_charge (hJ : regular P J) (hp : P.Finite) (hO : IsGaussRegion O S N)
    (hs : ∀ p ∈ P, p ∉ frontier O) (hc : HasCompactSupport ⇑χ)
    (hχ : ∀ p ∈ P, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => O.indicator (fun _ => (1 : ℝ)) p) :
    Integrable (fun u => flux J u (N u)) S ∧
      -(∫ u, flux J u (N u) ∂S) = charge J χ := by
  obtain ⟨η, ψ, hη, hψ, hsub, ho, he⟩ := Surface.boundary_cutoff hO.isOpen hO.compact hp hs
  let F : Current := fun x => (ψ - η) x • J x
  have hz (p) (h : p ∈ P) :
      ((ψ - η : RealTest) : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => 0 := by
    filter_upwards [(he p h).1, (he p h).2] with u hu hv
    change ψ u - η u = 0
    rw [hu, hv, sub_self]
  have hF : ContDiff ℝ 1 F := localized_smooth hJ ((ψ - η).smooth 1) hz
  obtain ⟨hi, hg⟩ := region_gauss hO hF (hψ.sub hη).smul_right
  have hb : (fun u => flux F u (N u)) =ᵐ[S] fun u => flux J u (N u) := by
    filter_upwards [hO.boundary] with u hu
    rw [hO.isOpen.frontier_eq] at hu
    have hzero : η u = 0 := image_eq_zero_of_notMem_tsupport (fun h => hu.2 (hsub h))
    have hval : F u = J u := by simp [F, hzero, (ho u hu.1).eq_of_nhds]
    simp only [flux, hval]
  have hd : (∫ u in O, divField F u) = ∫ u in O, -density J η u := by
    rw [show divField F = density J (ψ - η) from (density_eq_div hJ hz).symm]
    refine setIntegral_congr_fun hO.isOpen.measurableSet fun u hu => ?_
    rw [density_sub, density_zero J (ho u (subset_closure hu)), zero_sub]
  have hr : (∫ u in O, density J η u) = charge J η := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    exact density_zero J (c := 0)
      (notMem_tsupport_iff_eventuallyEq.mp fun h => hu (hsub h))
  refine ⟨hi.congr hb, ?_⟩
  rw [← integral_congr_ae hb, ← hg, hd, integral_neg, neg_neg, hr]
  exact charge_congr hJ hη hc (fun p h => ⟨_, (he p h).1⟩)
    (fun p h => (he p h).1.trans (hχ p h).symm)

end StressTensor.IsingIII.WardCharge.Observable.Local.Flux
end
