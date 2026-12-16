module

public import UniqueCFT.Conformal.Transfer.HeatRatio
public import UniqueCFT.Conformal.Magnetic.HeatPivot
public import UniqueCFT.Lattice.TwoPoint.Profile
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Locality and positivity of the reference magnetic windows

The same time-one unit window is used at every small radius. This
makes the comparison coefficient independent of the test heat time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Metric Entropy.Kosaki Coupling
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum GNS.Spectrum.Wick
open Diamond.Domain.Magnetic.Plane
open scoped InnerProductSpace

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (P : Profile) (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) (hR : IsWightmanReconstruction μ R)
    {h d : ℝ}

def windowTest (h : ℝ) (hh : 0 < h) : Lp ℝ 2 μ.toMeasure :=
  P.limit hμ (standardTrial h hh)

def pivotTest : Lp ℝ 2 μ.toMeasure :=
  shiftLp hμ (timeShiftVec 2 1) (windowTest P hμ 1 zero_lt_one)

def windowVector (h : ℝ) (hh : 0 < h) : GNS.space R :=
  magneticVector P hμ hK hR (standardTrial h hh)

def pivotVector : GNS.space R :=
  (timeHeat R).T 1 (windowVector P hμ hK hR 1 zero_lt_one)

include hK in
theorem windowTest_mem (hh : 0 < h) :
    windowTest P hμ h hh ∈ lpMeas ℝ ℝ (localField (proxyBall 0 h)) 2 μ.toMeasure := by
  have hlocal := (P.regular_radial hμ hK).limit_local (standardTrial h hh)
  have hsub : thickening h (planeLift '' region (standardTrial h hh)) ⊆ proxyBall 0 h := by
    intro w hw
    obtain ⟨_, ⟨z,hz,rfl⟩, hw'⟩ := mem_thickening_iff.mp hw
    have hd : dist (planeLift z) (planeLift 0) ≤ 2*h := (Narrow.Germ.lift_distance _ _).trans
      (mem_closedBall.mp ((standardTrial_unit h hh).region_subset hz))
    exact mem_ball.mpr ((dist_triangle _ (planeLift z) _).trans_lt
      (by linarith only [hd, hw', hh]))
  exact lpMeas_mono _ ((localGerm_le_planeGerm _).trans
    ((planeGerm_le_localField _ hh).trans (localField_mono hsub))) hlocal

include hK in
theorem pivotTest_mem (hd : 0 < d) (hd' : 7*d < 1) :
    pivotTest P hμ ∈ lpMeas ℝ ℝ (localField (farAbove 0 d)) 2 μ.toMeasure :=
  StripWindow.Interior.shift_far_real hμ 0 hd hd'
    ((P.regular_radial hμ hK).onTrials (standardTrial 1 zero_lt_one)).property

include hK in
theorem pivot_lower (hh : 0 < h) (hh' : h ≤ 1) :
    radial K 4 ≤ ⟪windowTest P hμ h hh,pivotTest P hμ⟫_ℝ := by
  rw [← Signed.integral_product]
  exact P.standard_overlap hμ hK hh hh'

theorem identification_window (hh : 0 < h) :
    (identification hμ hR (windowVector P hμ hK hR h hh)).val =
      complexVector (windowTest P hμ h hh) := by
  rw [windowVector, identification_magnetic]
  rfl

theorem pivot_pair (B : GNS.space R) :
    ⟪pivotVector P hμ hK hR,B⟫_ℂ =
      ⟪complexVector (pivotTest P hμ),(identification hμ hR B).val⟫_ℂ := by
  rw [pivotVector, ← (identification hμ hR).inner_map_map, project hμ hR zero_le_one,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right, receiving,
    identification_window, sampleShift, complexVector_comp]
  rfl

theorem pivot_window (hh : 0 < h) :
    ⟪pivotVector P hμ hK hR,windowVector P hμ hK hR h hh⟫_ℂ =
      Complex.ofReal ⟪windowTest P hμ h hh,pivotTest P hμ⟫_ℝ := by
  rw [pivot_pair, identification_window, complexVector_inner, real_inner_comm]

def realCoefficient (h : ℝ) (hh : 0 < h) (B : GNS.space R) : ℝ :=
  (⟪pivotVector P hμ hK hR,B⟫_ℂ).re /
    (⟪pivotVector P hμ hK hR,windowVector P hμ hK hR h hh⟫_ℂ).re

theorem pivot_positive (hh : 0 < h) (hh' : h ≤ 1) :
    0 < (⟪pivotVector P hμ hK hR,windowVector P hμ hK hR h hh⟫_ℂ).re := by
  rw [pivot_window, Complex.ofReal_re]
  exact (TwoPoint.radial_pos hμ hK (by norm_num : (0 : ℝ) < 4)).trans_le
    (pivot_lower P hμ hK hh hh')

theorem coefficient_eq_real (hh : 0 < h) (B : GNS.space R)
    (hb : complexVector (realPart (identification hμ hR B).val) =
      (identification hμ hR B).val) :
    heatCoefficient hμ hR B (windowTest P hμ h hh) (pivotTest P hμ) =
      Complex.ofReal (realCoefficient P hμ hK hR h hh B) := by
  rw [heatCoefficient_real hμ hR _ _ _ hb, realCoefficient,
    pivot_window, Complex.ofReal_re, pivot_pair]
  have he := complexVector_inner (pivotTest P hμ) (realPart (identification hμ hR B).val)
  rw [hb] at he
  rw [he, Complex.ofReal_re]

end UniqueCFT.Transfer
end
