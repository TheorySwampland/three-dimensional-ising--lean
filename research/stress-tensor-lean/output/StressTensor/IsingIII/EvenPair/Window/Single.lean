module

public import StressTensor.IsingIII.EvenPair.Window.Average
public import StressTensor.IsingIII.EvenPair.Point.Basic
import IsingI.Auxiliary

/-! An average of translates of a concentrating magnetic window
converges strongly to the magnetic vector of the averaging profile.
Only bounded scalar averages are applied to a moving vector. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Window

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace
open StressTensor.IsingIII.EvenPair.Point (single pair_first window)

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

#check @Plane.identification_magnetic
#check @Plane.magneticVector_move
#check @Plane.smearing
#check @Wick.identification
#check @RealTime.Unit.Model.identification_vacuum
#check @EuclideanField.subsequential_limit_has_correlation_kernel
#check @heat_translation
#check @timeHeat_tendsto

theorem single_identification {K : CorrelationKernel}
    (hK : RepresentsSeparatedMoments (Probe.law μ p) K) (u : Plane.trials) :
    M.J (single M hμ F u) = Plane.magneticVector F hμ hK M.reconstruction u := by
  apply (Wick.identification hμ M.reconstruction).injective
  rw [Plane.identification_magnetic]
  change M.identification hμ (single M hμ F u) = Plane.planeVector F hμ hK u
  apply (pair_first M hμ F u).unique
  rw [M.identification_vacuum]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (F.limit hμ u),
    Entropy.Planar.vacuum_ae Coupling.globalGerm (Probe.law μ p).toMeasure] with ω h₁ h₂
  change Entropy.Kosaki.complexVector (F.limit hμ u) ω =
    F.limit hμ u ω • (Entropy.Planar.vacuum Coupling.globalGerm (Probe.law μ p).toMeasure).val ω
  rw [h₂, Complex.real_smul, mul_one]
  exact h₁

theorem single_move (X : Plane.Place) (u : Plane.trials) :
    single M hμ F (Plane.moveTrial X u) =
      GNS.translation R (Plane.join 0 X) (single M hμ F u) := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a _ hμ
  apply M.J.injective
  rw [M.translation, single_identification M hμ F hK, single_identification M hμ F hK,
    Plane.magneticVector_move]

theorem heat_single {K : CorrelationKernel}
    (hK : RepresentsSeparatedMoments (Probe.law μ p) K) {t : ℝ} (ht : 0 < t)
    (u : Plane.trials) :
    (timeHeat R).T t (single M hμ F u) =
      spatialAverage R u (M.J.symm (Plane.heatPoint F hμ hK M.reconstruction t)) := by
  apply M.J.injective
  rw [M.heat ht.le, single_identification M hμ F hK, Plane.smearing F hμ hK M.reconstruction ht,
    spatialAverage_apply]
  refine Eq.trans ?_ (M.J.toLinearIsometry.integral_comp_comm _)
  apply integral_congr_ae
  refine .of_forall fun y => ?_
  change u.val y • GNS.translation M.S (Plane.join 0 y) _ =
    M.J (u.val y • GNS.translation R (Plane.join 0 y) (M.J.symm _))
  rw [← Complex.coe_smul, ← Complex.coe_smul, map_smul, M.translation,
    LinearIsometryEquiv.apply_symm_apply]

theorem single_swap (u v : Plane.trials) :
    spatialAverage R u (single M hμ F v) = spatialAverage R v (single M hμ F u) := by
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p a _ hμ
  refine tendsto_nhds_unique_of_eventuallyEq (timeHeat_tendsto R _) (timeHeat_tendsto R _) ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have he (w : Plane.trials) (x : GNS.space R) :
      (timeHeat R).T t (spatialAverage R w x) = spatialAverage R w ((timeHeat R).T t x) :=
    spatialAverage_commute w (fun y z => heat_translation R Diamond.time time_future ht.le _ z) x
  rw [he, he, heat_single M hμ F hK ht, heat_single M hμ F hK ht, spatialAverage_swap]

theorem single_average (u : Plane.trials) :
    Tendsto (fun n => spatialAverage R u (single M hμ F (Plane.pointTrial n))) atTop
      (𝓝 (single M hμ F u)) :=
  (spatialAverage_tendsto _).congr fun n => single_swap M hμ F (Plane.pointTrial n) u

#check @single_identification
#print axioms single_identification
#check @single_move
#print axioms single_move
#check @heat_single
#print axioms heat_single
#check @single_swap
#print axioms single_swap
#check @single_average
#print axioms single_average

end StressTensor.IsingIII.EvenPair.Window
end
