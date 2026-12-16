module

public import UniqueCFT.Conformal.Diamond.ShapeDerivative
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! Small-window limits from finite dilation and boost covariance on
ordinary translated tests. The motion of the internal window coordinate
disappears at zero width, leaving only the scalar dilation weight. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- Motion of the internal coordinates of the window. -/
structure Motion where
  act : ℝ × Point 2 → Point 2
  smooth : ContDiff ℝ 1 act
  identity : ∀ z, act (0,z) = z

/-- The finite dilation in real spacetime. -/
def dilation : Motion where
  act p := Real.exp p.1 • p.2
  smooth := by fun_prop
  identity z := by simp

/-- The standard positive boost along a spatial basis vector. -/
def boost (j : Fin 2) : Motion where
  act p := p.2 +
    ((Real.cosh p.1 - 1) * p.2 0 + Real.sinh p.1 * p.2 j.succ) • time +
    ((Real.cosh p.1 - 1) * p.2 j.succ + Real.sinh p.1 * p.2 0) • space j
  smooth := by fun_prop
  identity z := by simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Point 2 → ℝ} {u : ℝ → Window E} {w : Shape} {F : Point 2 → E}
    {m : Motion} {β : ℝ} {X : ℝ → E}

/-- The spacetime smear is bounded even when the bare field is not. -/
def Window.smearMap (v : Window E) (hf : LocalTest f) : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := v.smear f
      map_add' := by
        intro ξ η
        have ha := integral_add (v.integrable_sample hf ξ) (v.integrable_sample hf η)
        simpa only [smear, sample, map_add, smul_add] using ha
      map_smul' := by
        intro t ξ
        simp only [smear, sample, map_smul, RingHom.id_apply, smul_comm (f _) t, integral_smul] }
    (∫ x, |f x|) (v.norm_smear f)

/-- Pair a finite internal motion with the translated field test F. -/
def movingTest (F : Point 2 → E) (β : ℝ) (m : Motion) (p : ℝ × ℝ × Point 2) : E :=
  Real.exp (p.2.1 * β) • F (p.1 • m.act p.2)

/-- Finite group covariance near parameter zero after smearing. The
orbit can be unbounded as the width shrinks. -/
def MotionReading (u : ℝ → Window E) (w : Shape) (f : Point 2 → ℝ)
    (F : Point 2 → E) (β : ℝ) (m : Motion) (X : ℝ → E) : Prop :=
  ∀ᶠ h in 𝓝[>] (0 : ℝ), ∃ y : ℝ → E, y 0 = (u h).v ∧ HasDerivAt y (X h) 0 ∧
    ∀ᶠ t in 𝓝 (0 : ℝ),
      (u h).smear f (y t) = ∫ z, movingTest F β m (h,t,z) ∂w.μ

variable [CompleteSpace E]

/-- Setting the group parameter to zero recovers the usual sharp
limit of a field smeared against an ordinary translated test. -/
theorem MotionReading.field (h : MotionReading u w f F β m X) (hs : Continuous F) :
    Tendsto (fun k => (u k).field f) (𝓝[>] 0) (𝓝 (F 0)) := by
  have ht := w.tendsto_average (F := fun p => F (p.1 • p.2))
    (hs.comp (continuous_fst.smul continuous_snd))
  simp only [zero_smul, integral_const, probReal_univ, one_smul] at ht
  refine ht.congr' ?_
  filter_upwards [h] with k hk
  obtain ⟨y, hy, _, he⟩ := hk
  simpa only [Window.field, movingTest, hy, zero_mul, Real.exp_zero, one_smul, m.identity]
    using he.self_of_nhds.symm

/-- The sharp limit of the smeared generator action. For a boost
the scalar weight is zero, so the entire expression vanishes. -/
theorem MotionReading.generator (h : MotionReading u w f F β m X)
    (hf : LocalTest f) (hs : ContDiff ℝ 1 F) :
    Tendsto (fun k => (u k).smear f (X k)) (𝓝[>] 0) (𝓝 (β • F 0)) := by
  have ht : ContDiff ℝ 1 (movingTest F β m) := by
    unfold movingTest
    exact ((contDiff_fst.comp contDiff_snd).mul contDiff_const).exp.smul
      (hs.comp (contDiff_fst.smul (m.smooth.comp contDiff_snd)))
  refine w.tendsto_derivative ht ?_ ?_
  · intro z
    simp only [movingTest, zero_smul]
    have hd := (((hasDerivAt_id' (0 : ℝ)).mul_const β).exp).smul_const (F 0)
    simpa using hd
  · filter_upwards [h] with k hk
    obtain ⟨y, _, hd, he⟩ := hk
    exact (((u k).smearMap hf).hasFDerivAt.comp_hasDerivAt 0 hd).congr_of_eventuallyEq
      (he.mono fun _ h' => h'.symm)

end UniqueCFT.Diamond
end
