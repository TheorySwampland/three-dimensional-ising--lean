module

public import StressTensor.Native.Sphere
import UniqueCFT.Field.GNS.SchwartzMotion
import UniqueCFT.Analysis.Coupling.Continuity
import UniqueCFT.Conformal.Radial.Strong

/-! At a nonzero normal the physical pullback is strongly continuous.
We compose two mirrors so that the limiting change of coordinates is
the identity, first on Schwartz functions and then on the field law. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational

open UniqueCFT MeasureTheory Filter QFTInfra.Foundation UniqueCFT.Coupling UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (rotationPointEquiv hermiteBasis)
open scoped Topology

theorem householder_continuousAt {y : Point 2} (hy : y ≠ 0) :
    ContinuousAt householder y := by
  have hs : Continuous sqLength := continuous_id.dotProduct continuous_id
  have hm : Continuous (fun z : Point 2 => Matrix.vecMulVec z z) :=
    continuous_id.matrix_vecMulVec continuous_id
  exact continuousAt_const.sub ((continuousAt_const.div hs.continuousAt
    (sqLength_pos hy).ne').smul hm.continuousAt)

theorem transform_continuousAt {y : Point 2} (hy : y ≠ 0) (A : Tensor) :
    ContinuousAt (fun z => transform (householder z) A) y := by
  have h : Continuous (fun Q : Tensor => transform Q A) :=
    (continuous_id.mul continuous_const).mul continuous_id.matrix_transpose
  exact h.continuousAt.comp (householder_continuousAt hy)

private def twice (y z : Point 2) : Point 2 ≃L[ℝ] Point 2 :=
  (rotationPointEquiv (householder y) (householder_orthogonal y)).trans
    (rotationPointEquiv (householder z) (householder_orthogonal z))

private theorem twice_tendsto {y : Point 2} (hy : y ≠ 0) :
    Tendsto (fun z => (twice y z).toContinuousLinearMap) (𝓝 y)
      (𝓝 (ContinuousLinearMap.id ℝ (Point 2))) := by
  have hc : ContinuousAt (fun z => (twice y z).toContinuousLinearMap) y := by
    refine continuousAt_clm_apply.mpr fun x => ?_
    have hm : Continuous (fun Q : Tensor => Q.mulVec ((householder y).mulVec x)) :=
      continuous_id.matrix_mulVec continuous_const
    exact hm.continuousAt.comp (householder_continuousAt hy)
  have he : (twice y y).toContinuousLinearMap = ContinuousLinearMap.id ℝ (Point 2) :=
    ContinuousLinearMap.ext (householder_twice y)
  rw [← he]
  exact hc.tendsto

theorem pull_tendsto {y : Point 2} (hy : y ≠ 0) (f : RealTest) :
    Tendsto (fun z => (mirror y).pull ((mirror z).pull f)) (𝓝 y) (𝓝 f) := by
  refine (UniqueCFT.GNS.tendsto_schwartz_comp (e := twice y) (twice_tendsto hy) f).congr
    fun z => SchwartzMap.ext fun x => ?_
  rw [Rigid.pull_apply, Rigid.pull_apply, mirror_motion, mirror_motion]
  rfl

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ)

theorem reflectLp_continuousAt {y : Point 2} (hy : y ≠ 0) (F : Ambient μ) :
    ContinuousAt (fun z => reflectLp hμ z F) y := by
  have h : Tendsto (fun z => reflectLp hμ y (reflectLp hμ z F)) (𝓝 y) (𝓝 F) := by
    have ht (ω : TemperedField) : Tendsto
        (fun z => fieldCoordinate ((mirror z).sample ((mirror y).sample ω)))
        (𝓝 y) (𝓝 (fieldCoordinate ω)) := by
      refine tendsto_pi_nhds.mpr fun i => ?_
      exact (ω.continuous.tendsto _).comp (pull_tendsto hy (hermiteBasis i))
    have hh := tendsto_pullback continuous_fieldCoordinate.measurable coordinate_comap.ge
      (fun z => ((mirror z).preserving hμ).comp ((mirror y).preserving hμ)) ht F
    exact hh.congr fun z => Lp.compMeasurePreserving_comp_apply F
      ((mirror z).preserving hμ) ((mirror y).preserving hμ)
  refine (((reflectLp hμ y).continuous.tendsto F).comp h).congr fun z => ?_
  exact reflectLp_twice hμ y _

theorem reflect_continuousAt {y : Point 2} (hy : y ≠ 0) (F : Space μ) :
    ContinuousAt (fun z => reflect hμ z F) y :=
  tendsto_subtype_rng.mpr (reflectLp_continuousAt hμ hy F.val)

end StressTensor.Native.Rational
end
