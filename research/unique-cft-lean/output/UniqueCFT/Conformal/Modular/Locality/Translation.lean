module

public import UniqueCFT.Conformal.Spectrum.Physical
import Mathlib.Tactic.Module

/-! Holomorphic spacelike translations of an arbitrary heated vector.
The two axes `time ± v` are allowed to be lightlike. Their complex
arguments add to the prescribed imaginary time, so the full open
strip is available. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open Diamond.Domain Complex Filter Set
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace

section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Differentiating a strongly holomorphic axis on a moving vector. -/
theorem axis_apply (A : TubeAxis H) {p : ℂ → ℂ} {g : ℂ → H} {z : ℂ}
    (hp : DifferentiableAt ℂ p z) (hg : DifferentiableAt ℂ g z) (hz : 0 < (p z).im) :
    DifferentiableAt ℂ (fun w => A.act (p w) (g w)) z := by
  have ho : {w : ℂ | 0 < w.im} ∈ 𝓝 (p z) :=
    (isOpen_lt continuous_const continuous_im).mem_nhds hz
  have hd := (((A.upper (g z)).hol.differentiableAt ho).comp z hp).hasDerivAt.tendsto_slope
  have hs : Tendsto p (𝓝[≠] z) (𝓝[{w : ℂ | 0 ≤ w.im}] (p z)) := by
    have hl := hp.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := ({z} : Set ℂ)ᶜ))
    exact tendsto_nhdsWithin_iff.mpr ⟨hl, (hl.eventually ho).mono
      fun w hw => (show 0 < (p w).im from hw).le⟩
  have he := A.tendsto_apply hz.le hs hg.hasDerivAt.tendsto_slope
  refine (hasDerivAt_iff_tendsto_slope.mpr ((he.add hd).congr' ?_)).differentiableAt
  exact .of_forall fun w => by
    simp only [slope_def_module, Function.comp_apply, map_smul, map_sub, ← smul_add,
      sub_add_sub_cancel]

private def offsetAxis (A : TubeAxis H) (t : ℝ) : TubeAxis H where
  act z := A.act (z + t)
  upper x := (A.upper x).shift (by simp : 0 ≤ (t : ℂ).im)

end

variable (R : WightmanFamily 2) (v : Point 2)
    (hp : Diamond.time + v ∈ closedFutureCone 2)
    (hm : Diamond.time - v ∈ closedFutureCone 2) {d : ℝ}

private theorem axis_pair (hd : 0 < d) (s : ℝ) (η : space R) :
    (axis R _ hp).act (vertical (d/2) + (s : ℂ)/2)
      ((axis R _ hm).act (vertical (d/2) - (s : ℂ)/2) η) =
      (timeHeat R).T d (translation R (s • v) η) := by
  let A := offsetAxis (axis R _ hp) (s/2)
  let B := offsetAxis (axis R _ hm) (-(s/2))
  have he (t : ℝ) : A.act t (B.act t η) =
      (axis R Diamond.time time_future).act (((2 : ℝ) : ℂ) * t)
        (translation R (s • v) η) := by
    unfold A B
    simp only [offsetAxis, ← ofReal_add, ← ofReal_mul, axis_real,
      ← ContinuousLinearMap.comp_apply, ← translation_add]
    rw [show (t + s/2) • (Diamond.time + v) + (t + -(s/2)) • (Diamond.time - v) =
      (2*t) • Diamond.time + s • v by module]
  have hh := (A.product (B.upper η)).unique
    (((axis R Diamond.time time_future).upper (translation R (s • v) η)).scale
      (by norm_num : (0 : ℝ) < 2)) he
    (by simpa using (half_pos hd).le : 0 ≤ (vertical (d/2)).im)
  have hv : ((2 : ℝ) : ℂ) * vertical (d/2) = vertical d := by
    unfold vertical
    push_cast
    ring
  rw [hv, axis_vertical] at hh
  simpa only [A, B, offsetAxis, ofReal_div, ofReal_neg, ofReal_ofNat, sub_eq_add_neg] using hh

include hp hm in
theorem heated_translation_vector (hd : 0 < d) (η : space R) :
    ∃ F : ℂ → space R, DifferentiableOn ℂ F {z : ℂ | |z.im| < d} ∧
      (∀ z : ℂ, |z.im| < d → ‖F z‖ ≤ ‖η‖) ∧
      ∀ s : ℝ, F s = (timeHeat R).T d (translation R (s • v) η) := by
  let p (z : ℂ) := vertical (d/2) + z/2
  let q (z : ℂ) := vertical (d/2) - z/2
  have h₁ (z : ℂ) (hz : |z.im| < d) : 0 < (p z).im := by
    simp [p]
    linarith only [(abs_lt.mp hz).1]
  have h₂ (z : ℂ) (hz : |z.im| < d) : 0 < (q z).im := by
    simp [q]
    linarith only [(abs_lt.mp hz).2]
  refine ⟨fun z => (axis R _ hp).act (p z) ((axis R _ hm).act (q z) η),
    ?_, ?_, fun s => axis_pair R v hp hm hd s η⟩
  · intro z hz
    have he : {w : ℂ | 0 < w.im} ∈ 𝓝 (q z) :=
      (isOpen_lt continuous_const continuous_im).mem_nhds (h₂ z hz)
    have hq : DifferentiableAt ℂ q z := by unfold q; fun_prop
    exact (axis_apply _ (by unfold p; fun_prop)
      ((((axis R _ hm).upper η).hol.differentiableAt he).comp z hq)
        (h₁ z hz)).differentiableWithinAt
  · intro z hz
    exact ((axis R _ hp).contract (h₁ z hz).le _).trans ((axis R _ hm).contract (h₂ z hz).le η)

include hp hm in
theorem heated_translation (hd : 0 < d) (ξ η : space R) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {z : ℂ | |z.im| < d} ∧
      ∀ s : ℝ, F s = ⟪ξ, (timeHeat R).T d (translation R (s • v) η)⟫_ℂ := by
  obtain ⟨F, hF, _, he⟩ := heated_translation_vector R v hp hm hd η
  exact ⟨fun z => ⟪ξ,F z⟫_ℂ, (innerSL ℂ ξ).differentiable.comp_differentiableOn hF,
    fun s => congrArg (inner ℂ ξ) (he s)⟩

end UniqueCFT.GNS.Spectrum.Wick
end
