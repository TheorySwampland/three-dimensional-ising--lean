module

public import UniqueCFT.Conformal.Magnetic.HeatStandard
public import UniqueCFT.Conformal.Domain.PlanarNet
public import UniqueCFT.Analysis.Modular.Truncation

/-!
# Logarithmic truncation of the plane magnetization

The actual operator is the bounded real multiplier transported by
the same unitary that realizes the heat semigroup. Its vacuum error
is computed exactly on the original Euclidean probability space.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Metric QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open GNS.Spectrum.Wick Coupling Entropy.Planar

attribute [local instance] plane_le

variable {Ω : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω] {ρ : Measure Ω}
    {f : Ω → ℝ} {M : ℝ}

theorem truncate_abs (hM : 0 ≤ M) (x : ℝ) : |Modular.truncate M x| ≤ M :=
  abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hM) (min_le_right _ _)⟩

theorem cutoff_record (hm : AEStronglyMeasurable[m] f ρ) (hM : 0 ≤ M) :
    RecordBound ρ m (fun ω => Modular.truncate M (f ω)) :=
  ⟨(Modular.truncate_continuous M).comp_aestronglyMeasurable hm,
    M,Eventually.of_forall fun _ => truncate_abs hM _⟩

theorem cutoff_op_bound [Fact (m ≤ m₀)] (hm : AEStronglyMeasurable[m] f ρ) (hM : 0 ≤ M) :
    ‖(cutoff_record hm hM).op‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul (f := ((cutoff_record hm hM).op x).val) (g := x.val)
  filter_upwards [(cutoff_record hm hM).op_ae x] with ω hω
  rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (truncate_abs hM _) (norm_nonneg _)

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)

def logHeight (K : CorrelationKernel) (h : ℝ) :=
  Real.sqrt (radial K h) * (1 + |Real.log h|)

theorem logHeight_nonneg (K : CorrelationKernel) (h : ℝ) : 0 ≤ logHeight K h := by
  unfold logHeight
  positivity

include hK in
theorem standard_measurable (h : ℝ) :
    AEStronglyMeasurable[globalGerm] (P.limit hμ (standardWindow h)) μ.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mp
    ((P.regular_radial hμ hK).onTrials (standardWindow h)).property

def logCutoff (h : ℝ) : GNS.space R →L[ℂ] GNS.space R :=
  (identification hμ hR).symm.conjStarAlgEquiv
    (cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h)).op

theorem logCutoff_apply (h : ℝ) (x : GNS.space R) :
    identification hμ hR (logCutoff P hμ hK hR h x) =
      (cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h)).op
        (identification hμ hR x) := by
  rw [logCutoff, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.apply_symm_apply]

theorem logCutoff_norm (h : ℝ) :
    ‖logCutoff P hμ hK hR h‖ ≤ Real.sqrt (radial K h) * (1 + |Real.log h|) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (logHeight_nonneg _ _)
  intro x
  rw [← (identification hμ hR).norm_map, logCutoff_apply, ← (identification hμ hR).norm_map x]
  exact (cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h)).op.le_of_opNorm_le
    (cutoff_op_bound (standard_measurable P hμ hK h) (logHeight_nonneg K h)) _

private theorem conjugate_self {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (e : E ≃ₗᵢ[ℂ] F) {A : E →L[ℂ] E} (h : IsSelfAdjoint A) :
    IsSelfAdjoint (e.conjStarAlgEquiv A) := by
  rw [IsSelfAdjoint, ← map_star, h.star_eq]

theorem logCutoff_self (h : ℝ) : IsSelfAdjoint (logCutoff P hμ hK hR h) :=
  conjugate_self (identification hμ hR).symm
    (cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h)).selfAdjoint

theorem logCutoff_mem (D : Records μ) {h : ℝ} (hh : 0 < h) :
    logCutoff P hμ hK hR h ∈ planeReading hμ hR D (ball 0 (3*h)) := by
  have hu : UnitTrial (standardWindow h) h := by
    rw [standardWindow_eq hh]
    exact standardTrial_unit _ _
  have hsub := hu.region_subset.trans
    (closedBall_subset_ball (by linarith only [hh] : 2*h < 3*h))
  have hm := mem_lpMeas_iff_aestronglyMeasurable.mp
    ((P.regular_radial hμ hK).limit_local (standardWindow h))
  exact D.represent_reading_mem (identification hμ hR).symm isOpen_ball
    (nonempty_ball.mpr (by positivity)) hsub (compact_region _)
    (cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h))
    (cutoff_record hm (logHeight_nonneg K h)).measurable

theorem logCutoff_error (h : ℝ) :
    ‖logCutoff P hμ hK hR h (GNS.vacuum R) - standardVector P hμ hK hR h‖ ^ 2 =
      ∫ ω, |Modular.truncate (logHeight K h) (P.limit hμ (standardWindow h) ω) -
        P.limit hμ (standardWindow h) ω| ^ 2 ∂μ.toMeasure := by
  let x := P.limit hμ (standardWindow h)
  let y := planeVector P hμ hK (standardWindow h)
  let b := cutoff_record (standard_measurable P hμ hK h) (logHeight_nonneg K h)
  let v := Entropy.Planar.vacuum globalGerm μ.toMeasure
  rw [← (identification hμ hR).norm_map, map_sub, logCutoff_apply, identification_vacuum,
    standardVector, identification_magnetic]
  change ‖(b.op v).val - y.val‖^2 = _
  rw [norm_sq]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (b.op v).val y.val, b.op_ae v, vacuum_ae globalGerm μ.toMeasure,
    Complex.ofRealCLM.coeFn_compLp x] with ω hs hb hv hx
  have hy : y.val ω = (x ω : ℂ) := hx
  rw [hs, Pi.sub_apply, hb, hy]
  have hv' : v.val ω = 1 := hv
  rw [hv', mul_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
