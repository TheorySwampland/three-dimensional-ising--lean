module

public import UniqueCFT.Conformal.Magnetic.TraceShift
public import UniqueCFT.Conformal.Spectrum.Actual
public import UniqueCFT.Conformal.Spectrum.Limit
public import UniqueCFT.Entropy.Kosaki.ComplexVector
public import Mathlib.Analysis.InnerProductSpace.StandardSubspace

/-!
# Magnetic vectors and their heat pairings

The field vector in the reconstructed Hilbert space is exactly the
complexified spatial trace. Its matrix element at any positive time
is the spatial covariance integral for the original Euclidean law.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Coupling
open GNS.Spectrum GNS.Spectrum.Wick Entropy.Kosaki
open scoped Topology InnerProductSpace

attribute [local instance] GNS.Spectrum.Wick.plane_le

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R)

/-- A real compact spatial test as a vector on the original plane. -/
def planeVector (u : trials) : Entropy.Planar.Space globalGerm μ.toMeasure :=
  ⟨complexVector (P.limit hμ u), complexVector_mem ((P.regular_radial hμ hK).onTrials u).property⟩

def magneticVector (u : trials) : GNS.space R :=
  (identification hμ hR).symm (planeVector P hμ hK u)

theorem identification_magnetic (u : trials) :
    identification hμ hR (magneticVector P hμ hK hR u) = planeVector P hμ hK u :=
  (identification hμ hR).apply_symm_apply _

theorem magneticVector_norm (u : trials) :
    ‖magneticVector P hμ hK hR u‖ = ‖P.limit hμ u‖ := by
  rw [magneticVector, LinearIsometryEquiv.norm_map]
  change ‖complexVector (P.limit hμ u)‖ = _
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), complexVector_inner, real_inner_self_eq_norm_sq]
  exact Real.sqrt_sq (norm_nonneg _)

theorem field_vacuum {f : RealTest} (hf : HasCompactSupport ⇑f) (s : ℝ) :
    (P.regular_radial hμ hK).reading.field (identification hμ hR) f s (GNS.vacuum R) =
      magneticVector P hμ hK hR ⟨sectionAt s f,section_mem hf s⟩ := by
  apply (identification hμ hR).injective
  rw [Reading.field_apply, identification_vacuum, Profile.Regular.reading_value _ hf,
    identification_magnetic]
  apply Product.multiply_eq
  let u : trials := ⟨sectionAt s f,section_mem hf s⟩
  filter_upwards [Complex.ofRealCLM.coeFn_compLp (P.limit hμ u),
    Entropy.Planar.vacuum_ae globalGerm μ.toMeasure] with ω h₁ h₂
  change complexVector (P.limit hμ u) ω =
    P.limit hμ u ω • (Entropy.Planar.vacuum globalGerm μ.toMeasure).val ω
  rw [h₂, Complex.real_smul, mul_one]
  exact h₁

theorem magnetic_projection {t : ℝ} (ht : 0 ≤ t) (u v : trials) :
    ⟪magneticVector P hμ hK hR u,(timeHeat R).T t (magneticVector P hμ hK hR v)⟫_ℂ =
      Complex.ofReal ⟪P.limit hμ u,shiftLp hμ (timeShiftVec 2 t) (P.limit hμ v)⟫_ℝ := by
  rw [← (identification hμ hR).inner_map_map, project hμ hR ht, identification_magnetic,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left, receiving, identification_magnetic]
  change ⟪complexVector (P.limit hμ u), sampleShift hμ t (complexVector (P.limit hμ v))⟫_ℂ = _
  rw [sampleShift, complexVector_comp, complexVector_inner]
  rfl

def heatKernel (K : CorrelationKernel) (t : ℝ) (z : Place × Place) :=
  separatedKernel K (timeShiftVec 2 t) z 0

open ClosedSubmodule in
theorem magnetic_pair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hst : 0 < s+t) (u v : trials) :
    ⟪(timeHeat R).T s (magneticVector P hμ hK hR u),
      (timeHeat R).T t (magneticVector P hμ hK hR v)⟫_ℝ =
    ∫ z, spatialWeight u v z * heatKernel K (s+t) z := by
  have hh (x y : GNS.space R) : ⟪(timeHeat R).T s x,y⟫_ℂ = ⟪x,(timeHeat R).T s y⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hs x y
  have hp : 0 < timeShiftVec 2 (s+t) 0 := by rwa [timeVec_zero]
  rw [inner_real_eq_re_inner, hh, ← (timeHeat R).add s t hs ht,
    magnetic_projection P hμ hK hR hst.le, Complex.ofReal_re, P.limit_shifted hμ hK hp]
  rfl

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
