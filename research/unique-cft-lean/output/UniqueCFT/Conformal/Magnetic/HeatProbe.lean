module

public import UniqueCFT.Conformal.Magnetic.HeatPoint
public import UniqueCFT.Conformal.Magnetic.HeatTranslation

/-! Spatially translating a compact test agrees with translating its
heated physical state. This identifies translates of the point vector
as strong limits of compact magnetic readings. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Coupling
open GNS.Spectrum GNS.Spectrum.Wick Entropy.Kosaki
open scoped Topology

def moveTrial (y : Place) (u : trials) : trials :=
  ⟨fun x => u.val (x-y), u.property.1.comp (contDiff_id.sub contDiff_const),
    u.property.2.comp_homeomorph (Homeomorph.subRight y)⟩

theorem moveTrial_apply (y : Place) (u : trials) (x : Place) :
    (moveTrial y u).val x = u.val (x-y) := rfl

theorem Profile.test_move (P : Profile) (y : Place) (u : trials) (n : ℕ) :
    P.test (moveTrial y u) n = GNS.shift (join 0 y) (P.test u n) := by
  apply SchwartzMap.ext
  intro x
  rw [P.test_apply, moveTrial_apply, GNS.shift_apply, P.test_apply, Pi.sub_apply,
    join_zero, sub_zero, foot_sub, foot_join]

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {t : ℝ}

include hK in
theorem Profile.limit_move (y : Place) (u : trials) :
    P.limit hμ (moveTrial y u) = shiftLp hμ (join 0 y) (P.limit hμ u) := by
  refine tendsto_nhds_unique_of_eventuallyEq (P.converges_radial hμ hK _)
    (((shiftLp hμ (join 0 y)).continuous.tendsto _).comp (P.converges_radial hμ hK u)) ?_
  exact Eventually.of_forall fun _ => by simp only [Function.comp_apply, test_move, shiftLp_vector]

theorem magneticVector_move (y : Place) (u : trials) :
    magneticVector P hμ hK hR (moveTrial y u) =
      GNS.translation R (join 0 y) (magneticVector P hμ hK hR u) := by
  apply (identification hμ hR).injective
  apply Subtype.ext
  rw [identification_spatial, identification_magnetic, identification_magnetic]
  change complexVector (P.limit hμ (moveTrial y u)) =
    Lp.compMeasurePreservingₗᵢ ℂ (Coupling.shift (join 0 y)) (shift_preserving hμ _)
      (complexVector (P.limit hμ u))
  rw [P.limit_move hμ hK, complexVector_comp]
  rfl

theorem moved_limit (ht : 0 < t) (y : Place) :
    Tendsto (fun n => (timeHeat R).T t
      (magneticVector P hμ hK hR (moveTrial y (pointTrial n))))
      atTop (𝓝 (GNS.translation R (join 0 y) (heatPoint P hμ hK hR t))) := by
  refine (((GNS.translation R (join 0 y)).continuous.tendsto _).comp
    (pointTrial_limit P hμ hK hR ht)).congr fun n => ?_
  rw [Function.comp_apply, magneticVector_move]
  exact (heat_translation R Diamond.time time_future ht.le _ _).symm

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
