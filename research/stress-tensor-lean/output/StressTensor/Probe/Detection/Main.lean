module

public import StressTensor.Probe.Detection.Point
public import NonzeroQFT.HankelBump
import Mathlib.Tactic.Linarith

/-! Averaging a nonzero shear reading inside the central cube. The
tensor test can have nonnegative scalar weight of mass one. No choice
of sign of the Ward response is required. -/

@[expose] public section
noncomputable section
namespace StressTensor.Probe

open Filter Metric MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial StressTensor.Shear
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isUnitBumpAt_unitBumpTest unitBumpTest)
open scoped Topology RealInnerProductSpace

/-- A unit-mass average in an arbitrarily small neighborhood detects a
nonzero value of a continuous scalar function at the origin. -/
theorem average_ne {F : Point 2 → ℝ} (hc : Continuous F) (hn : F 0 ≠ 0)
    {r : ℝ} (hr : 0 < r) :
    ∃ ρ : RealTest, HasCompactSupport ⇑ρ ∧ (∀ x, 0 ≤ ρ x) ∧ (∫ x, ρ x) = 1 ∧
      (∀ x ∈ tsupport ⇑ρ, ‖x‖ < r) ∧ (∫ x, ρ x * F x) ≠ 0 := by
  have hp : ∀ᶠ x in 𝓝 (0 : Point 2), 0 < F x * F 0 :=
    (hc.continuousAt.mul continuousAt_const).eventually_const_lt (mul_self_pos.mpr hn)
  obtain ⟨s, hs, hsub⟩ := Metric.mem_nhds_iff.mp hp
  let t := min (r/2) (s/2)
  have ht : 0 < t := lt_min (half_pos hr) (half_pos hs)
  let ρ := unitBumpTest 0 t ht
  have hρ := isUnitBumpAt_unitBumpTest 0 t ht
  have ha : tsupport ⇑ρ ⊆ closedBall 0 t := closure_minimal hρ.support isClosed_closedBall
  have hpos (x) (hx : x ∈ tsupport ⇑ρ) : 0 < F x * F 0 :=
    hsub (closedBall_subset_ball ((min_le_right ..).trans_lt (half_lt_self hs)) (ha hx))
  have hu (x) (hx : x ∈ tsupport ⇑ρ) : ‖x‖ < r := by
    simpa only [dist_zero_right] using
      (mem_closedBall.mp (ha hx)).trans_lt ((min_le_left ..).trans_lt (half_lt_self hr))
  refine ⟨ρ,hρ.hasCompactSupport,hρ.nonneg,hρ.mass,hu,?_⟩
  have hi : Integrable (fun x => ρ x * F x * F 0) volume :=
    ((ρ.continuous.mul hc).integrable_of_hasCompactSupport
      (hρ.hasCompactSupport.mul_right (f' := F))).mul_const _
  have hg (x) : 0 ≤ ρ x * F x * F 0 := by
    by_cases hx : ρ x = 0
    · simp [hx]
    rw [mul_assoc]
    exact mul_nonneg (hρ.nonneg x) (hpos x (subset_tsupport _ hx)).le
  have hh : 0 < ∫ x, ρ x * F x * F 0 := by
    apply (integral_pos_iff_support_of_nonneg hg hi).mpr
    have hm : 0 < ∫ x, ρ x := by rw [show (∫ x, ρ x) = 1 from hρ.mass]; exact one_pos
    refine ((integral_pos_iff_support_of_nonneg hρ.nonneg ρ.integrable).mp hm).trans_le
      (measure_mono ?_)
    intro x hx
    exact mul_ne_zero (mul_ne_zero hx (left_ne_zero_of_mul (hpos x (subset_tsupport _ hx)).ne')) hn
  rw [integral_mul_const] at hh
  exact left_ne_zero_of_mul hh.ne'

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {hμ : IsSubsequentialScalingLimit ν p a μ}
    (hcf : IsConformalField μ Δ) (P : Native.Response hμ hcf.1)
    (V : Point 2 → ℝ → Ambient μ) (hm : Lower.Magnetic μ Δ)
    (hr : Lower.Reads (P.data V).stress) (j : Unit.Channel)

include hr hm

/-- The probe and both magnetic windows may be chosen nonnegative, and
the two magnetic windows can have disjoint closed supports. -/
theorem positive_detector :
    ∃ D : Detector (P.data V).stress j, (∀ x, 0 ≤ D.ρ x) ∧ (∫ x, D.ρ x) = 1 ∧
      (∀ i x, 0 ≤ D.f i x) ∧ Disjoint (tsupport ⇑(D.f 0)) (tsupport ⇑(D.f 1)) := by
  obtain ⟨f,g,he,hn⟩ := point_detector hcf P V hm hr j
  let F (x : Point 2) := ⟪(P.data V).stress x (1/4) j.polarization, hm.vector f g⟫
  have hc : Continuous F := by
    unfold F
    simp only [P.stress_image]
    exact (shiftLp_continuous hμ _).inner continuous_const
  obtain ⟨ρ,hρ,hpos,h1,hi,hne⟩ := average_ne hc hn (show 0 < (1:ℝ)/8 by norm_num)
  have hf : StressEnergyTensor.IsCompactFamily ![f,g] := by
    intro i
    fin_cases i
    · exact he.compact_f
    exact he.compact_g
  have ho : ∀ i, ∀ y ∈ tsupport ⇑(![f,g] i), 1 / 2 < ‖y‖ := by
    intro i y hy
    fin_cases i
    · exact exterior_norm (he.outside_f hy)
    exact exterior_norm (he.outside_g hy)
  have hp : ∀ i x, 0 ≤ ![f,g] i x := by
    intro i
    fin_cases i
    · exact he.nonneg_f
    exact he.nonneg_g
  refine ⟨⟨ρ, ![f,g], hf, hρ, hi, ho, ?_⟩, hpos, h1, hp, he.disjoint⟩
  have heq := Detector.response_eq hm (Detect.native_linear hcf P V) j ρ ![f,g]
  simp_rw [heq]
  exact hne

theorem detector : Nonempty (Detector (P.data V).stress j) := by
  obtain ⟨D,_⟩ := positive_detector hcf P V hm hr j
  exact ⟨D⟩

/-- The same detector in unbundled form, at the fixed physical
shell radius one quarter. -/
theorem detect_window :
    ∃ ρ f g : RealTest, HasCompactSupport ⇑ρ ∧ HasCompactSupport ⇑f ∧
      HasCompactSupport ⇑g ∧ (∀ x ∈ tsupport ⇑ρ, ‖x‖ < 1/8) ∧
      (∀ y ∈ tsupport ⇑f, 1/2 < ‖y‖) ∧ (∀ y ∈ tsupport ⇑g, 1/2 < ‖y‖) ∧
      (∫ x, ρ x * ⟪(P.data V).stress x (1/4) j.polarization, hm.vector f g⟫) ≠ 0 := by
  obtain ⟨D⟩ := detector hcf P V hm hr j
  refine ⟨D.ρ, D.f 0, D.f 1, D.compact, D.family 0, D.family 1, D.inner,
    D.outer 0, D.outer 1, ?_⟩
  rw [← D.value_eq hm (Detect.native_linear hcf P V)]
  exact D.value_ne

end StressTensor.Probe
end
