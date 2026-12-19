module

public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Point
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Motion
public import StressTensor.IsingIII.RadialSpin.Intrinsic.Chart.Narrow.Basic
import Mathlib.Tactic.FinCases

/-! The test transported by k is defined for every compactly supported
magnetic window avoiding the pole, on either side of the sphere. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Intrinsic

open MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open UniqueCFT.GNS.Spectrum UniqueCFT.Entropy.Kosaki
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

attribute [local instance] Wick.plane_le

open StressTensor.IsingIII.DoubleCone

def kMoved (f : RealTest) : RealTest :=
  Chart.last.pull ((mirror (Radial.axis 1)).pull ((mirror (Radial.axis 0)).pull f))

section Window

variable {f : RealTest} (Δ : ℝ) (hf : HasCompactSupport ⇑f) (hp : ex ∉ tsupport ⇑f)

include hf hp in
theorem kMoved_good : Kelvin.Good (kMoved f) := by
  have he (r : Rigid) (g : RealTest) : tsupport ⇑(r.pull g) = r.motion ⁻¹' tsupport ⇑g := by
    rw [show ⇑(r.pull g) = ⇑g ∘ ⇑r.motion from funext (r.pull_apply g), tsupport_comp_eq_preimage]
  have h₀ : (mirror (Radial.axis 0)).motion
      ((mirror (Radial.axis 1)).motion (Chart.last.motion 0)) = ex := by
    funext i
    fin_cases i <;> norm_num [mirror_axis, Chart.last_apply, ex]
  refine ⟨Chart.last.pull_compact (Rigid.pull_compact _ (Rigid.pull_compact _ hf)), ?_⟩
  simp only [kMoved, he, Set.mem_preimage, h₀]
  exact hp

open scoped Classical in
/-- The image window, with zero chosen for inputs outside its test domain. -/
def kTest (Δ : ℝ) (f : RealTest) : RealTest :=
  if hg : Kelvin.Good (kMoved f) then
    Diamond.scaleTest Δ (Real.log 2) (Chart.first.pull (Kelvin.test Δ (kMoved f) hg))
  else 0

include hf hp in
theorem kTest_apply (y : Point 2) :
    kTest Δ f y = (2 : ℝ) ^ (Δ-3) * radius (Chart.first.motion ((1/2 : ℝ) • y)) ^ (2*Δ-6) *
      f (kBack y) := by
  rw [kTest, dite_eq_left (kMoved_good hf hp), Diamond.scaleTest_apply, Rigid.pull_apply,
    Kelvin.test_apply, kMoved, Rigid.pull_apply, Rigid.pull_apply, Rigid.pull_apply,
    show Real.exp (-Real.log 2) = 1 / 2 by rw [Real.exp_neg, Real.exp_log zero_lt_two, one_div],
    Real.rpow_def_of_pos zero_lt_two, mul_assoc]
  rfl

include hf hp in
theorem kTest_k (x : Point 2) (hx : x ≠ ex) :
    kTest Δ f (k x) = euclideanScale x ^ (Δ-3) * f x := by
  rw [kTest_apply Δ hf hp, kBack_k hx, chartWeight_k Δ hx]

include hf hp in
theorem kTest_support : tsupport ⇑(kTest Δ f) ⊆ k '' tsupport ⇑f := by
  have hc : ContinuousOn k (tsupport ⇑f) := fun _ hx =>
    (continuousAt_k (fun he => hp (he ▸ hx))).continuousWithinAt
  refine closure_minimal ?_ (hf.image_of_continuousOn hc).isClosed
  intro y hy
  change kTest Δ f y ≠ 0 at hy
  rw [kTest_apply Δ hf hp] at hy
  have hback : kBack y ∈ tsupport ⇑f := subset_tsupport ⇑f (right_ne_zero_of_mul hy)
  exact ⟨kBack y, hback, kBack_injective (kBack_k (fun he => hp (he ▸ hback)))⟩

end Window

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ : ℝ} {φ : TemperedField ≃ᵐ TemperedField}
    (hμ : IsSubsequentialScalingLimit ν p a μ)
    (h : Kelvin.Reads μ Δ φ) (hs : IsScaleCovariant μ Δ)

include hμ h hs in
theorem kSample_test {f : RealTest} (hf : HasCompactSupport ⇑f) (hp : ex ∉ tsupport ⇑f) :
    ∀ᵐ ω ∂μ.toMeasure, kSample Δ φ ω f = ω (kTest Δ f) := by
  have hg := kMoved_good hf hp
  have hm := (Chart.first.preserving hμ).comp (sample_preserving hs (-Real.log 2))
  filter_upwards [hm.quasiMeasurePreserving.ae (h _ hg)] with ω hw
  change φ (Chart.first.sample (Radial.sample Δ (-Real.log 2) ω)) (kMoved f) = _
  change φ (Chart.first.sample (Radial.sample Δ (-Real.log 2) ω)) (kMoved f) =
    Chart.first.sample (Radial.sample Δ (-Real.log 2) ω) (Kelvin.test Δ (kMoved f) hg) at hw
  rw [hw, Rigid.sample_apply, Radial.sample_apply, neg_neg, kTest, dite_eq_left hg]

end StressTensor.IsingIII.RadialSpin.Intrinsic
end
