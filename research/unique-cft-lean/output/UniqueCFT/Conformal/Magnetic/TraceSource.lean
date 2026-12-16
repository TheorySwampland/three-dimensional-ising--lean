module

public import UniqueCFT.Conformal.Magnetic.TraceCutoff

/-! The sharp-time source admits a sequence of bounded local real
multipliers for every fixed positive spatial width. This approximation
can be used for modular domain membership without a uniform operator
norm bound as the truncation is removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Metric QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick Coupling Entropy.Planar
open scoped Topology

attribute [local instance] plane_le

private theorem self_transport {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} (h : IsSelfAdjoint A) :
    IsSelfAdjoint (e.conjStarAlgEquiv A) := by
  rw [IsSelfAdjoint, ← map_star, h.star_eq]

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)

theorem standard_source (D : Records μ) {h : ℝ} (hh : 0 < h) :
    ∃ A : ℕ → GNS.space R →L[ℂ] GNS.space R,
      (∀ n, A n ∈ planeReading hμ hR D (ball 0 (3*h)) ∧ IsSelfAdjoint (A n)) ∧
      Tendsto (fun n => A n (GNS.vacuum R)) atTop (𝓝 (standardVector P hμ hK hR h)) := by
  let I := identification hμ hR
  let x := P.limit hμ (standardWindow h)
  let v := Entropy.Planar.vacuum globalGerm μ.toMeasure
  let y := planeVector P hμ hK (standardWindow h)
  have hf := standard_measurable P hμ hK h
  have hu : UnitTrial (standardWindow h) h := by
    rw [standardWindow_eq hh]
    exact standardTrial_unit _ _
  have hsub := hu.region_subset.trans
    (closedBall_subset_ball (by linarith only [hh] : 2*h < 3*h))
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp
    ((P.regular_radial hμ hK).limit_local (standardWindow h))
  refine ⟨fun n => I.symm.conjStarAlgEquiv (record hf n).op, fun n => ⟨?_,?_⟩, ?_⟩
  · exact D.represent_reading_mem I.symm isOpen_ball (nonempty_ball.mpr (by positivity))
      hsub (compact_region _) (record hf n) (record hm n).measurable
  · exact self_transport I.symm (record hf n).selfAdjoint
  have hp : Product x v y := by
    filter_upwards [vacuum_ae globalGerm μ.toMeasure, Complex.ofRealCLM.coeFn_compLp x]
      with ω hv hx
    have hy : y.val ω = (x ω : ℂ) := hx
    have hv' : v.val ω = 1 := hv
    rw [hy, hv', Complex.real_smul, mul_one]
  have hl := (I.symm.continuous.tendsto y).comp (hp.truncate_limit hf)
  have hI : I (GNS.vacuum R) = v := identification_vacuum hμ hR
  have hY : I (standardVector P hμ hK hR h) = y :=
    identification_magnetic P hμ hK hR _
  rw [show standardVector P hμ hK hR h = I.symm y by
    rw [← hY, LinearIsometryEquiv.symm_apply_apply]]
  refine hl.congr fun n => ?_
  change I.symm ((record hf n).op v) = I.symm ((record hf n).op (I (GNS.vacuum R)))
  rw [hI]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
