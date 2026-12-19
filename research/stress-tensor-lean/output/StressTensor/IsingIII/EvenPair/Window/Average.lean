module

public import UniqueCFT.Conformal.Magnetic.HeatSpatial

/-! Spatial averages of the original translation action. Commutation
of translations lets the shrinking profile act on the fixed vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Window

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

#check @Plane.integrable_spatial_orbit
#check @Plane.trial_integrable
#check @Plane.UnitTrial.average_limit
#check @GNS.translation_add
#check @GNS.norm_translation
#check @GNS.continuous_translation
#check @ContinuousLinearMap.integral_comp_comm
#check @tendsto_iff_norm_sub_tendsto_zero

def spatialAverage (R : WightmanFamily 2) (u : Plane.trials) : GNS.space R →L[ℂ] GNS.space R :=
  LinearMap.mkContinuous
    { toFun := fun x => ∫ y, u.val y • GNS.translation R (Plane.join 0 y) x
      map_add' := by
        intro x y
        simp only [map_add, smul_add]
        exact integral_add (Plane.integrable_spatial_orbit R u x) (Plane.integrable_spatial_orbit R u y)
      map_smul' := by
        intro c x
        simp only [map_smul, RingHom.id_apply]
        rw [← integral_smul]
        exact integral_congr_ae (.of_forall fun _ => smul_comm _ _ _) }
    (∫ y, ‖u.val y‖) (by
      intro x
      refine (norm_integral_le_integral_norm _).trans_eq ?_
      simp only [norm_smul, GNS.norm_translation, integral_mul_const])

variable {R : WightmanFamily 2}

theorem spatialAverage_apply (u : Plane.trials) (x : GNS.space R) :
    spatialAverage R u x = ∫ y, u.val y • GNS.translation R (Plane.join 0 y) x := rfl

theorem spatialAverage_commute (u : Plane.trials) {A : GNS.space R →L[ℂ] GNS.space R}
    (h : ∀ (y : Plane.Place) (x : GNS.space R), A (GNS.translation R (Plane.join 0 y) x) =
      GNS.translation R (Plane.join 0 y) (A x)) (x : GNS.space R) :
    A (spatialAverage R u x) = spatialAverage R u (A x) := by
  rw [spatialAverage_apply, spatialAverage_apply, ← A.integral_comp_comm
    (Plane.integrable_spatial_orbit R u x)]
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [← Complex.coe_smul, map_smul, h, Complex.coe_smul])

theorem spatialAverage_swap (u v : Plane.trials) (x : GNS.space R) :
    spatialAverage R u (spatialAverage R v x) = spatialAverage R v (spatialAverage R u x) := by
  refine spatialAverage_commute v (fun y z => ?_) x
  symm
  refine spatialAverage_commute u (fun w a => ?_) z
  rw [← ContinuousLinearMap.comp_apply, ← GNS.translation_add,
    ← ContinuousLinearMap.comp_apply, ← GNS.translation_add, add_comm]

theorem spatialAverage_tendsto (x : GNS.space R) :
    Tendsto (fun n => spatialAverage R (Plane.pointTrial n) x) atTop (𝓝 x) := by
  let f (y : Plane.Place) := ‖GNS.translation R (Plane.join 0 y) x - x‖
  have hc : Continuous f :=
    (((GNS.continuous_translation R x).comp (Plane.smooth_join 0).continuous).sub
      continuous_const).norm
  have hb (y) : |f y| ≤ ‖x‖ + ‖x‖ := by
    unfold f
    rw [abs_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans_eq (by rw [GNS.norm_translation])
  have ht := Plane.UnitTrial.average_limit Plane.pointTrial_unit HeatField.scale_tendsto hc hb
  have hj : Plane.join 0 0 = 0 := by
    funext i
    cases i using Fin.cases <;> simp
  have hf : f 0 = 0 := by simp [f, hj, GNS.translation_zero]
  rw [hf] at ht
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  let u := Plane.pointTrial n
  have hu : Plane.UnitTrial u (HeatField.scale n) := Plane.pointTrial_unit n
  have he : spatialAverage R u x - x =
      ∫ y, (u.val y • GNS.translation R (Plane.join 0 y) x - u.val y • x) := by
    rw [integral_sub (Plane.integrable_spatial_orbit R u x)
      ((Plane.trial_integrable u).smul_const x), integral_smul_const, hu.mass, one_smul]
    rfl
  change ‖spatialAverage R u x - x‖ ≤ ∫ y, u.val y * f y
  rw [he]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  exact integral_congr_ae (.of_forall fun y => by
    dsimp only
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hu.nonneg y)])

#check @spatialAverage
#print axioms spatialAverage
#check @spatialAverage_apply
#print axioms spatialAverage_apply
#check @spatialAverage_commute
#print axioms spatialAverage_commute
#check @spatialAverage_swap
#print axioms spatialAverage_swap
#check @spatialAverage_tendsto
#print axioms spatialAverage_tendsto

end StressTensor.IsingIII.EvenPair.Window
end
