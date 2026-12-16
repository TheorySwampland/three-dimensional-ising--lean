module

public import UniqueCFT.Field.PlaneRemovalMoment
public import UniqueCFT.Lattice.TwoPoint.Profile
public import UniqueCFT.Limit.DilationMesh
public import NonzeroQFT.HankelBump
import IsingI.Window.Variance
import IsingI.Moments
import NonGaussianQFT.Fourier.Energy
import NonGaussianQFT.Mirror.MMS
import NonGaussianQFT.Scale.Ratio

/-!
# Unit-mass tests at arbitrary positive radii

The variance of a translated bump is at most a fixed multiple of the
radial two-point function at its own radius. Only the single prescribed
sequence of meshes is used.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneTrace

open PlaneRemoval Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (axialCorrelation IsUnitBumpAt
  unitBumpTest isUnitBumpAt_unitBumpTest)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState
  (hasEnergyBound selectionMMS axial_antitone)
open scoped Topology

theorem normalization_upper (ν : CriticalState) (p : NormalizationTest) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in 𝓝[>] (0 : ℝ),
      normalization ν p a ^ 2 ≤ C * axialCorrelation ν ⌊a⁻¹⌋₊ := by
  obtain ⟨C,hC,h⟩ := IsingI.Window.variance_upper ν p
  obtain ⟨D,hD,hd⟩ := (hasEnergyBound ν).exists_susceptibility_le_axial (selectionMMS ν)
  refine ⟨C*D,by positivity,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with a ha ha'
  have hp := Nat.ceil_pos.mpr (inv_pos.mpr (show 0 < a from ha'))
  rw [mul_assoc]
  refine ha.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (axial_antitone ν (Nat.floor_le_ceil _)) hD.le)
  rw [div_le_iff₀ (by positivity),mul_right_comm]
  exact hd _ hp

/-- The reference profile is fixed throughout all changes of radius. -/
def seed : NormalizationTest where
  test := unitBumpTest 0 1 zero_lt_one
  nonnegative := (isUnitBumpAt_unitBumpTest 0 1 zero_lt_one).nonneg
  nonzero := by
    intro h
    have he := (isUnitBumpAt_unitBumpTest 0 1 zero_lt_one).mass
    rw [h] at he
    simp at he

def scaled (r : ℝ) (hr : 0 < r) : RealTest :=
  (r⁻¹ ^ 3 : ℝ) • (dilateProbe seed r⁻¹ (inv_pos.mpr hr)).test

def bump (x : Point 2) (r : ℝ) (hr : 0 < r) : RealTest :=
  (scaled r hr).compSubConstCLM ℝ x

theorem bump_unit (x : Point 2) (r : ℝ) (hr : 0 < r) : IsUnitBumpAt (bump x r hr) x r := by
  have h : IsUnitBumpAt seed.test 0 1 := isUnitBumpAt_unitBumpTest 0 1 zero_lt_one
  have he (y : Point 2) : bump x r hr y = r⁻¹ ^ 3 * seed.test (r⁻¹ • (y-x)) := rfl
  refine ⟨fun y => (he y).ge.trans' (mul_nonneg (by positivity) (h.nonneg _)),?_,?_⟩
  · simp_rw [he]
    have hn : Module.finrank ℝ (Point 2) = 3 := by
      change Module.finrank ℝ (Fin 3 → ℝ) = 3
      rw [Module.finrank_pi,Fintype.card_fin]
    rw [integral_const_mul,integral_sub_right_eq_self (fun y => seed.test (r⁻¹ • y)) x,
      Measure.integral_comp_inv_smul_of_nonneg volume _ hr.le,hn,h.mass,smul_eq_mul,
      mul_one,inv_pow,inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]
  · intro y hy
    have hu := h.support (show r⁻¹ • (y-x) ∈ Function.support ⇑seed.test from fun hc =>
      (Function.mem_support.mp hy) (by rw [he,hc,mul_zero]))
    rw [Metric.mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg
      (inv_pos.mpr hr).le,inv_mul_le_iff₀ hr,mul_one] at hu
    exact Metric.mem_closedBall.mpr ((dist_eq_norm _ _).trans_le hu)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
  {μ : FieldLaw} {K : CorrelationKernel}

theorem scaled_limit (hμ : IsSubsequentialScalingLimit ν p a μ) {r : ℝ} (hr : 0 < r) :
    Tendsto (fun j => normalization ν seed (r⁻¹ * a j) ^ 2 / normalization ν p (a j) ^ 2)
      atTop (𝓝 (second μ (scaled r hr))) := by
  let q := dilateProbe seed r⁻¹ (inv_pos.mpr hr)
  have hl := ((IsingI.tendsto_normalization_ratio (ν := ν) hμ q).const_mul (r⁻¹ ^ 3)).pow 2
  have hn := second_nonneg μ q.test
  unfold second at hn
  rw [mul_pow,Real.sq_sqrt hn] at hl
  have he : second μ (scaled r hr) = (r⁻¹ ^ 3) ^ 2 * second μ q.test := by
    unfold second scaled
    simp only [map_smul,smul_eq_mul,mul_pow,integral_const_mul]
    rfl
  rw [he]
  refine hl.congr fun j => ?_
  rw [normalization_dilate ν seed (hμ.1.1 j) (inv_pos.mpr hr),← mul_div_assoc,div_pow]

theorem bump_bound (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hK : RepresentsSeparatedMoments μ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ x r (hr : 0 < r), second μ (bump x r hr) ≤ D * radial K r := by
  obtain ⟨D,hD,h⟩ := normalization_upper ν seed
  refine ⟨D,hD,?_⟩
  intro x r hr
  rw [bump,second_translate hμ]
  apply le_of_tendsto_of_tendsto (scaled_limit (ν := ν) hμ hr)
    ((TwoPoint.tendsto_radial (ν := ν) hμ hK hr).const_mul D)
  have ht : Tendsto (fun j => r⁻¹ * a j) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j =>
      mul_pos (inv_pos.mpr hr) (hμ.1.1 j)⟩
    simpa only [mul_zero] using hμ.1.2.const_mul r⁻¹
  filter_upwards [ht.eventually h] with j hj
  rw [mul_inv,inv_inv,← div_eq_mul_inv] at hj
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hj (sq_nonneg _)

end UniqueCFT.PlaneTrace
end
