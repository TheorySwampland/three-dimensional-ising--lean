module

public import StressTensor.Native.Cut.Main
public import StressTensor.Native.Rational.Limit.Transfer
public import StressTensor.Native.Rational.Limit.Error
import StressTensor.Unit.Ratio.Basic
import StressTensor.Affine.Rotated.Comparison

/-! Compare the two grid orientations at fixed relative width before
taking the outer limit. The common ordinary model keeps the original
field normalization and arbitrary initial width schedule. -/

@[expose] public section
noncomputable section
namespace StressTensor.Native.Rational.Limit

open Filter QFTInfra.Foundation QFTModel.Ising3D UniqueCFT.Radial
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open StressTensor.Affine StressTensor.Native.Fourier
open scoped Topology

/-- The rotated cell experiment, at fixed physical cutoff and ratio,
has the same limit as the ordinary one with reflected exterior test. -/
def FixedCosine (ν : CriticalState) (z : ℝ → NormalizationFactor) : Prop :=
  ∀ (d : Cut.Stage) (M : ℕ), d.M = (M:ℝ) →
    ∀ (F : ∀ n, Rotated.Frame (d.s n)) (y : Point 2),
      (∀ n, (F n).U = householder y) → ∀ (A : Tensor) (f : UnitTest),
      Tendsto (fun n => rotated d ν z (transform (householder y) A) f M F n -
        ordinary d ν z A (reflected y f) n) atTop (𝓝 0)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {W : WightmanFamily 2} {Δ : ℝ} {d : Cut.Stage} {M : ℕ} {l : Values}

theorem rotated_limit (h : IsMagneticCFTLimit ν z μ W Δ) (hf : FixedCosine ν z)
    (hM : d.M = (M:ℝ)) (hl : d.Moments ν z (Bump.φ 1) l)
    {q : ℕ} (hq : Odd q) {y : Point 2} (hy : Rotated.IntegralAt q (householder y))
    (A : Tensor) (f : UnitTest) :
    Tendsto (rotated (regrid d hq) ν z (transform (householder y) A) f M (frame d hq hy))
      atTop (𝓝 (l A false (reflected y f))) := by
  have hr := hf (regrid d hq) M hM (frame d hq hy) y (fun _ => rfl) A f
  have hh := hr.add (ordinary_limit h hM hl hq A (reflected y f))
  rw [zero_add] at hh
  exact hh.congr fun _ => sub_add_cancel _ _

theorem compare (h : IsMagneticCFTLimit ν z μ W Δ)
    (hf : FixedCosine ν z)
    {q : ℕ} (hq : Odd q) {y : Point 2} (hy : Rotated.IntegralAt q (householder y))
    (A : Tensor) :
    ∃ C c η : ℝ, 0 ≤ C ∧ 0 < c ∧ 0 < η ∧
      ∀ (d : Cut.Stage) (l : Values), d.δ < c → d.δ^(-(1/2:ℝ)) < d.M →
        (∃ M : ℕ, d.M = (M:ℝ)) → d.Moments ν z (Bump.φ 1) l → ∀ f : UnitTest,
        |l (transform (householder y) A) false f - l A false (reflected y f)| ≤
          C * (d.δ^η + d.δ) := by
  obtain ⟨ε, η, κ, he, hη, hk, hh⟩ := Rotated.cut_comparison ν
    (transform (householder y) A) (Bump.φ 1) Bump.phi_inner
  obtain ⟨C, c, hC, hcp, hu⟩ := error_bound he hk hh
  refine ⟨C, c, η, hC, hcp, hη, ?_⟩
  rintro d l hd hm ⟨M, hM⟩ hl f
  exact hu (regrid d hq) M hM hd hm (frame d hq hy) z f _ _
    (ordinary_limit h hM hl hq (transform (householder y) A) f)
    (rotated_limit h hf hM hl hq hy A f)

theorem residual (h : IsMagneticCFTLimit ν z μ W Δ) (hf : FixedCosine ν z)
    (d : ℕ → Cut.Stage) (l : ℕ → Values)
    (hδ : Tendsto (fun j => (d j).δ) atTop (𝓝[>] 0))
    (hm : ∀ j, (d j).δ^(-(1/2:ℝ)) < (d j).M)
    (hM : ∀ j, ∃ L : ℕ, (d j).M = (L:ℝ))
    (hl : ∀ j, (d j).Moments ν z (Bump.φ 1) (l j))
    {q : ℕ} (hq : Odd q) {y : Point 2} (hy : Rotated.IntegralAt q (householder y))
    (A : Tensor) (b : Bool) (f : UnitTest) :
    Tendsto (fun j => l j (transform (householder y) A) b f - l j A b (reflected y f))
      atTop (𝓝 0) := by
  by_cases hb : b = true
  · subst b
    simp only [sine_zero (hl _), sub_self, tendsto_const_nhds]
  have hb' : b = false := Bool.eq_false_iff.mpr hb
  subst b
  obtain ⟨C, c, η, _, hcp, hη, hh⟩ := compare h hf hq hy A
  have ht : Tendsto (fun j => (d j).δ) atTop (𝓝 0) := hδ.mono_right nhdsWithin_le_nhds
  have hu := (((Unit.Ratio.small_power hη).comp hδ).add ht).const_mul C
  rw [zero_add, mul_zero] at hu
  refine squeeze_zero_norm' ?_ hu
  filter_upwards [ht.eventually_lt_const hcp] with j hj
  rw [Real.norm_eq_abs]
  exact hh _ _ hj (hm j) (hM j) (hl j) f

theorem of_frames (h : IsMagneticCFTLimit ν z μ W Δ)
    (hf : FixedCosine ν z) : Cut.MirrorLimit ν z := by
  intro d l hδ hm hM hl i hi A _ _ f
  obtain ⟨q, hq, hy⟩ := Rotated.odd_householder i hi
  exact residual h hf d l hδ hm hM hl hq hy A false f

end StressTensor.Native.Rational.Limit
end
