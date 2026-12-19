module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Slab.Basic
public import StressTensor.IsingIII.WardCharge.Observable.Local.Flux.Density
import StressTensor.IsingIII.RealTime.Oscillation.Window
import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! The bottom, top and spatial readings equal the smooth local charge.
The difference of the spatial and spacetime cutoffs removes the anchor
from the divergence calculation. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Slab

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Diamond.Domain.Magnetic
open Plane (Place)
open scoped Topology ContDiff SchwartzMap

variable {P : Set (Point 2)} {J : Flux.Current} {a : ℝ} {η : 𝓢(Place, ℝ)} {χ : RealTest}

def field (J : Flux.Current) (η : 𝓢(Place, ℝ)) (χ : RealTest) : Flux.Current :=
  fun p => (η (Plane.foot p) - χ p) • J p

private def spatial : Point 2 →L[ℝ] Place :=
  ContinuousLinearMap.pi (fun i : Fin 2 => ContinuousLinearMap.proj i.succ)

private theorem window_zero (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1) :
    (fun p => η (Plane.foot p) - χ p) =ᶠ[𝓝 (0 : Point 2)] fun _ => 0 := by
  have he : ∀ᶠ p in 𝓝 (0 : Point 2), η (Plane.foot p) = 1 :=
    (Plane.continuous_foot.tendsto 0).eventually hη₀
  filter_upwards [he, hχ₀] with p hp hp'
  rw [hp, hp', sub_self]

/-- The current is only assumed regular off the insertions. -/
theorem field_smooth (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1) (p : Point 2) (hp : |p 0| ≤ a) :
    ContDiffAt ℝ 1 (field J η χ) p := by
  by_cases hn : p ∈ P
  · rw [hP p hn hp]
    apply (contDiffAt_const (c := (0 : Fin 3 → ℂ))).congr_of_eventuallyEq
    filter_upwards [window_zero hη₀ hχ₀] with q hq
    rw [field, hq, zero_smul]
  have h : ContDiff ℝ 1 Plane.foot := spatial.contDiff
  exact (((η.smooth 1).comp h).sub (χ.smooth 1)).contDiffAt.smul (hJ p hn).1

theorem field_div (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1) (p : Point 2) (hp : |p 0| ≤ a) :
    Flux.divField (field J η χ) p = sideDensity J η p - Flux.density J χ p := by
  by_cases hn : p ∈ P
  · rw [hP p hn hp, sideDensity_zero J (p := 0) hη₀, Flux.density_zero J hχ₀, sub_zero]
    exact Flux.div_zero_of_vanishing J (window_zero hη₀ hχ₀)
  have hproj : HasFDerivAt Plane.foot spatial p := spatial.hasFDerivAt
  have hd : HasFDerivAt (fun q => η (Plane.foot q) - χ q)
      ((fderiv ℝ η (Plane.foot p)).comp spatial - fderiv ℝ χ p) p :=
    ((η.differentiable _).hasFDerivAt.comp p hproj).sub (χ.differentiable p).hasFDerivAt
  have ht : spatial (Pi.single 0 1) = 0 := by
    funext i
    simp [spatial]
  have hs (i : Fin 2) : spatial (Pi.single i.succ 1) = Pi.single i 1 := by
    funext j
    simp [spatial, Pi.single_apply]
  unfold field
  rw [Flux.div_smul (hJ p hn).1 (hJ p hn).2 hd.differentiableAt]
  simp only [hd.fderiv, sub_apply, ContinuousLinearMap.comp_apply, Complex.ofReal_sub,
    sub_mul, Finset.sum_sub_distrib, Flux.density, Ward.partial_apply]
  rw [Fin.sum_univ_succ]
  simp only [ht, hs, map_zero, Complex.ofReal_zero, zero_mul, zero_add, sideDensity]

theorem field_face (J : Flux.Current) (η : 𝓢(Place, ℝ))
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) {t : ℝ} (ht : |t| = a) (y : Place) :
    field J η χ (Plane.join t y) 0 = (η y : ℂ) * J (Plane.join t y) 0 := by
  have hn : Plane.join t y ∉ tsupport ⇑χ := by
    intro h
    exact (lt_irrefl a) (by simpa only [Plane.join_zero, ht] using hχa _ h)
  simp only [field, Plane.foot_join, image_eq_zero_of_notMem_tsupport hn, sub_zero,
    Pi.smul_apply, Complex.real_smul]

private theorem cutoff_constant (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) :
    ∀ p ∈ P, ∃ c : ℝ, (χ : Point 2 → ℝ) =ᶠ[𝓝 p] fun _ => c := by
  intro p hp
  by_cases h : p ∈ tsupport ⇑χ
  · rw [hP p hp (hχa p h).le]
    exact ⟨1, hχ₀⟩
  exact ⟨0, notMem_tsupport_iff_eventuallyEq.mp h⟩

theorem density_slice_integrable (hJ : Flux.regular P J) (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hχ : HasCompactSupport ⇑χ) (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) (t : ℝ) :
    Integrable (fun y => Flux.density J χ (Plane.join t y)) volume := by
  have hc := Flux.density_continuous hJ (cutoff_constant hP hχ₀ hχa)
  refine slice_integrable (hχ.isCompact.image Plane.continuous_foot)
    (fun _ => hc.continuousAt) ?_
  intro p hp
  exact Flux.density_zero J (c := 0) (notMem_tsupport_iff_eventuallyEq.mp
    fun h => hp ⟨p, h, rfl⟩)

theorem charge_interval (ha : 0 < a) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hχ : HasCompactSupport ⇑χ) (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) :
    IntervalIntegrable (fun t => ∫ y, Flux.density J χ (Plane.join t y)) volume (-a) a ∧
    Flux.charge J χ = ∫ t in -a..a, ∫ y, Flux.density J χ (Plane.join t y) := by
  have hi := Flux.density_integrable hJ hχ (cutoff_constant hP hχ₀ hχa)
  have hp : Integrable (fun z : Place × ℝ => Flux.density J χ (Plane.join z.2 z.1))
      (volume.prod volume) := RealTime.Oscillation.pack_volume.integrable_comp_of_integrable hi
  refine ⟨hp.integral_prod_right.intervalIntegrable, ?_⟩
  rw [intervalIntegral.integral_of_le (neg_le_self ha.le)]
  refine (RealTime.Oscillation.pack_volume.integral_comp' (Flux.density J χ)).symm.trans
    ((integral_prod_symm _ hp).trans ?_)
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero ?_).symm
  intro t ht
  have hz (y : Place) : Flux.density J χ (Plane.join t y) = 0 := by
    refine Flux.density_zero J (c := 0) (notMem_tsupport_iff_eventuallyEq.mp ?_)
    intro h
    have hb := hχa _ h
    rw [Plane.join_zero, abs_lt] at hb
    exact ht ⟨hb.1, hb.2.le⟩
  simp only [hz, integral_zero]

/-- Formula (3.6) with the bottom, top and spatial terms separated.
Neither endpoint needs a limiting prescription. -/
theorem charge_eq (ha : 0 < a) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ : HasCompactSupport ⇑χ) (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) :
    Flux.charge J χ = face J η (-a) - face J η a + ∫ t in -a..a, side J η t := by
  have hz (p : Point 2) (hp : Plane.foot p ∉ tsupport ⇑η ∪ Plane.foot '' tsupport ⇑χ) :
      field J η χ p = 0 := by
    have h₁ : Plane.foot p ∉ tsupport ⇑η := fun h => hp (Or.inl h)
    have h₂ : p ∉ tsupport ⇑χ := fun h => hp (Or.inr ⟨p, h, rfl⟩)
    rw [field, image_eq_zero_of_notMem_tsupport h₁, image_eq_zero_of_notMem_tsupport h₂,
      sub_zero, zero_smul]
  have hd := integral_div ha.le (hη.isCompact.union (hχ.isCompact.image Plane.continuous_foot))
    (field_smooth hJ hP hη₀ hχ₀) hz
  have hb : |-a| = a := by rw [abs_neg, abs_of_pos ha]
  simp_rw [field_face J η hχa (abs_of_pos ha), field_face J η hχa hb] at hd
  obtain ⟨hi, hc⟩ := charge_interval ha hJ hP hχ hχ₀ hχa
  have he : face J η a - face J η (-a) = (∫ t in -a..a, side J η t) - Flux.charge J χ := by
    unfold face
    rw [← hd, hc, ← intervalIntegral.integral_sub (side_integrable ha hJ hP hη hη₀) hi]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le (neg_le_self ha.le)] at ht
    rw [side_eq, ← integral_sub (sideDensity_integrable hJ hP hη hη₀ (abs_le.mpr ht))
      (density_slice_integrable hJ hP hχ hχ₀ hχa t)]
    refine integral_congr_ae (.of_forall fun y => ?_)
    exact field_div hJ hP hη₀ hχ₀ _ (by rw [Plane.join_zero]; exact abs_le.mpr ht)
  calc
    Flux.charge J χ = (∫ t in -a..a, side J η t) -
        ((∫ t in -a..a, side J η t) - Flux.charge J χ) := (sub_sub_cancel _ _).symm
    _ = _ := by rw [← he, sub_eq_add_neg, neg_sub, add_comm]

/-- The same identity with the two endpoint values under one integral. -/
theorem charge_eq_integral (ha : 0 < a) (hJ : Flux.regular P J)
    (hP : ∀ p ∈ P, |p 0| ≤ a → p = 0)
    (hη : HasCompactSupport ⇑η) (hη₀ : (η : Place → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχ : HasCompactSupport ⇑χ) (hχ₀ : (χ : Point 2 → ℝ) =ᶠ[𝓝 0] fun _ => 1)
    (hχa : ∀ p ∈ tsupport ⇑χ, |p 0| < a) :
    Flux.charge J χ =
      (∫ y, (η y : ℂ) * (J (Plane.join (-a) y) 0 - J (Plane.join a y) 0)) +
      ∫ t in -a..a, ∫ y, ∑ i : Fin 2,
        (fderiv ℝ η y (Pi.single i 1) : ℂ) * J (Plane.join t y) i.succ := by
  rw [charge_eq ha hJ hP hη hη₀ hχ hχ₀ hχa, face_sub ha hJ hP hη]
  rfl

end StressTensor.IsingIII.WardCharge.Observable.Local.Slab
end
