module

public import StressTensor.IsingIII.FieldIdentity.Point.Frequency
public import StressTensor.IsingIII.FieldIdentity.Heat.Main
public import StressTensor.IsingIII.OPE.Buffered.Tube.Vector.Analytic
public import StressTensor.IsingIII.RealTime.Band.Commute

/-! # Physical heat evolution of the Fourier–Laplace boundary -/

@[expose] public section
noncomputable section

namespace StressTensor.IsingIII.FieldIdentity

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT UniqueCFT.GNS.Spectrum
open scoped InnerProductSpace Topology ComplexConjugate

open OSReconstruction
open UniqueCFT.Diamond.Domain
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint timeAxis ray imagPart imagPart_ray)
open scoped SchwartzMap

variable {R : WightmanFamily 2}

namespace VacuumMap

variable (T : VacuumMap R)

theorem wave_diff : DifferentiableOn ℂ T.wave (SCV.TubeDomain cone) :=
  OPE.Buffered.Tube.value_differentiableOn _ _ _ _ _ _

theorem orbit_integrable (f : 𝓢(Point 2, ℂ)) (x : GNS.space R) :
    Integrable (fun p => f p • GNS.translation R p x) := by
  refine (f.integrable.norm.mul_const ‖x‖).mono'
    ((f.continuous.smul (GNS.continuous_translation R x)).aestronglyMeasurable) ?_
  exact .of_forall fun p => by rw [norm_smul, GNS.norm_translation]

/-- Integrate translations of a vector against a fixed test. This is
bounded even though the field operator that produced the vector need
not be bounded. -/
def orbit (R : WightmanFamily 2) (f : 𝓢(Point 2, ℂ)) : GNS.space R →L[ℂ] GNS.space R :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ p, f p • GNS.translation R p x
      map_add' := by
        intro x y
        simp only [map_add, smul_add]
        exact integral_add (orbit_integrable f x) (orbit_integrable f y)
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun p => smul_comm _ _ _) }
    (∫ p, ‖f p‖) (by
      intro x
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, GNS.norm_translation, integral_mul_const])

theorem orbit_time (f : 𝓢(Point 2, ℂ)) (x : GNS.space R) (t : ℝ) :
    orbit R f ((GNS.timeGroup R Diamond.time).U t x) =
      (GNS.timeGroup R Diamond.time).U t (orbit R f x) := by
  let a := t • Diamond.time
  change (∫ p, f p • GNS.translation R p (GNS.translation R a x)) =
    GNS.translation R a (∫ p, f p • GNS.translation R p x)
  rw [← (GNS.translation R a).integral_comp_comm (orbit_integrable f x)]
  refine integral_congr_ae (.of_forall fun p => ?_)
  dsimp only
  rw [map_smul, ← ContinuousLinearMap.comp_apply, ← GNS.translation_add, add_comm p a,
    GNS.translation_add, ContinuousLinearMap.comp_apply]

/-- Every positive imaginary time gives the physical heat evolution
of the original smeared vacuum vector. -/
theorem smear (hT : T.Spectral) (ht : T.Covariant) {s : ℝ} (hs : 0 < s)
    (f : 𝓢(Point 2, ℂ)) (hf : HasCompactSupport (⇑f)) :
    (timeHeat R).T s (T f) = ∫ x, f x • GNS.translation R x (T.damped s) := by
  let v := fun z : ℂ => orbit R f (T.wave (timeAxis z))
  have hd : DifferentiableOn ℂ v EOW.UpperHalfPlane := by
    have haxis : Differentiable ℂ timeAxis := by
      unfold timeAxis ray
      fun_prop
    exact (orbit R f).differentiable.comp_differentiableOn
      (T.wave_diff.comp haxis.differentiableOn (fun _ h => axis_mem h))
  have he (t s : ℝ) (hs : 0 < s) :
      v ((t : ℂ) + vertical s) = (GNS.timeGroup R Diamond.time).U t (v (vertical s)) := by
    unfold v
    rw [T.time_translate hT ht _ _ hs, orbit_time]
    rfl
  have hb : Tendsto (fun s : ℝ => v (vertical s)) (𝓝[>] 0) (𝓝 (T f)) :=
    T.boundary hT ht f hf
  exact (heat_of_boundary (positiveSpectrum R Diamond.time time_future) hd he hb hs).symm

theorem heat_smul (s : ℝ) (c : ℂ) (x : GNS.space R) :
    (timeHeat R).T s (c • x) = c • (timeHeat R).T s x :=
  map_smul (continuation (positiveSpectrum R Diamond.time time_future) (vertical s)) c x

/-- Equality of the unit-damped points determines all compact smears.
No inverse of the heat operator is required. -/
theorem eq_of_damped {S : VacuumMap R} (hT : T.Spectral) (ht : T.Covariant)
    (hS : S.Spectral) (hr : S.Covariant) {c : ℂ} (h : T.damped 1 = c • S.damped 1)
    (f : 𝓢(Point 2, ℂ)) (hf : HasCompactSupport (⇑f)) : T f = c • S f := by
  apply RealTime.Band.heat_injective (positiveSpectrum R Diamond.time time_future) zero_le_one
  change (timeHeat R).T 1 (T f) = (timeHeat R).T 1 (c • S f)
  rw [heat_smul, T.smear hT ht one_pos f hf, S.smear hS hr one_pos f hf, h]
  exact map_smul (orbit R f) c (S.damped 1)

end VacuumMap

end StressTensor.IsingIII.FieldIdentity
