module

public import UniqueCFT.Conformal.Domain.SliceShift
public import UniqueCFT.Conformal.Domain.SharpGNS

/-! A sharp-time field can be specified by restricting spacetime tests
to time slices. No topology on the space of such restrictions is needed.
A uniform estimate on compact sets gives the required time derivative. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic

open QFTInfra.Foundation QFTModel.Ising3D GNS.Spectrum Filter Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {hU : PositiveSpectrum U}
    {A : RealTest →ₗ[ℝ] ℝ → E → E} {f : RealTest}

/-- A pointwise radius bound on a spacetime test. -/
def Within (L : ℝ) (f : RealTest) : Prop := ∀ z : Point 2, L < ‖z‖ → f z = 0

theorem within_of_compact (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ L : ℝ, 0 < L ∧ Within L f := by
  obtain ⟨L, hL⟩ := (show IsCompact (tsupport (f : Point 2 → ℝ)) from hf).isBounded.exists_norm_le
  exact ⟨|L|+1, by positivity, fun z hz => image_eq_zero_of_notMem_tsupport
    (fun h => hz.not_ge ((hL z h).trans ((le_abs_self _).trans (le_add_of_nonneg_right one_pos.le))))⟩

def derivativeTest (f : RealTest) : RealTest := GNS.testDerivative (-time) f

theorem derivativeTest_compact (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    HasCompactSupport (derivativeTest f : Point 2 → ℝ) := by
  have he : derivativeTest f = -timeTest f := by
    ext z
    rw [derivativeTest, GNS.testDerivative_apply, neg_apply, timeTest_apply,
      shiftDerivative, map_neg]
  rw [he]
  exact (compact_timeTest hf).neg

def size (f : RealTest) : ℝ := SchwartzMap.seminorm ℝ 0 0 f

theorem size_nonneg (f : RealTest) : 0 ≤ size f :=
  (norm_nonneg _).trans (SchwartzMap.norm_le_seminorm ℝ f 0)

theorem size_continuous : Continuous size :=
  (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_seminorm (0,0)

/-- The remainder of the time derivative difference quotient. -/
def errorTest (f : RealTest) (r : ℝ) : RealTest :=
  r⁻¹ • (GNS.shift (r • (-time)) f - f) - derivativeTest f

theorem errorTest_tendsto (f : RealTest) :
    Tendsto (fun r => size (errorTest f r)) (𝓝[≠] 0) (𝓝 0) := by
  have ht := (GNS.tendsto_shift_quotient (-time) f).sub_const (derivativeTest f)
  rw [show GNS.testDerivative (-time) f - derivativeTest f = 0 from sub_self _] at ht
  have hh := (size_continuous.tendsto 0).comp ht
  rw [show size 0 = 0 from map_zero _] at hh
  exact hh

theorem errorTest_within (hf : HasCompactSupport (f : Point 2 → ℝ)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ r in 𝓝[≠] (0 : ℝ), Within L (errorTest f r) := by
  obtain ⟨K, hK, h₁⟩ := within_of_compact hf
  obtain ⟨D, hD, h₂⟩ := within_of_compact (derivativeTest_compact hf)
  refine ⟨K+D+‖time‖, by positivity, ?_⟩
  have hn : ∀ᶠ r in 𝓝 (0 : ℝ), r ∈ Ioo (-1) 1 := Ioo_mem_nhds (by norm_num) zero_lt_one
  filter_upwards [hn.filter_mono nhdsWithin_le_nhds] with r hr
  intro z hz
  have hb : ‖r • (-time)‖ ≤ ‖time‖ := by
    rw [norm_smul, Real.norm_eq_abs, norm_neg]
    exact mul_le_of_le_one_left (norm_nonneg _) (abs_lt.mpr hr).le
  have hc : K < ‖z - r • (-time)‖ := by
    linarith [norm_sub_norm_le z (r • (-time))]
  simp only [errorTest, sub_apply, smul_apply, GNS.shift_apply, h₁ _ hc,
    h₁ _ (by linarith [norm_nonneg time] : K < ‖z‖),
    h₂ _ (by linarith [norm_nonneg time] : D < ‖z‖), sub_zero, smul_zero]

/-- Dependence on the time slice and a uniform estimate on tests
supported in a fixed ball. -/
structure Spatial (hU : PositiveSpectrum U) (A : RealTest →ₗ[ℝ] ℝ → E → E) where
  exponent : ℝ
  subcritical : exponent < 1
  same : ∀ f g : RealTest, ∀ s r : ℝ,
    (∀ z : Point 2, z 0 = s → f z = g (z + (r-s) • time)) →
      ∀ x ∈ core (groupHeat hU), A f s x = A g r x
  symmetric : ∀ f : RealTest, HasCompactSupport (f : Point 2 → ℝ) →
    ∀ s : ℝ, Symmetric (groupHeat hU) (A f s)
  estimate : ∀ L : ℝ, 0 < L → ∃ C : ℝ, 0 ≤ C ∧ ∀ f : RealTest, Within L f →
    ∀ s : ℝ, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x,
      ‖A f s ((groupHeat hU).T t x)‖ ≤ C * size f * t^(-exponent) * ‖x‖

end UniqueCFT.Diamond.Domain.Magnetic
end
