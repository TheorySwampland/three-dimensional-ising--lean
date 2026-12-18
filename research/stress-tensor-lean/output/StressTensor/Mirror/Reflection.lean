module

public import StressTensor.Mirror.Weak
public import StressTensor.Shear.Diagonal
import UniqueCFT.Lattice.Report.Spatial.Coordinate
import UniqueCFT.Conformal.Radial.MirrorField
import Mathlib.Tactic.FinCases

/-! Exact identification of the spin permutations acting on the
magnetization with reflections on continuum test points. -/

@[expose] public section
noncomputable section
namespace StressTensor.Mirror

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Radial (axis mirror mirror_axis mirror_apply reflectLp spinLp)
open UniqueCFT.Report.Spatial (Cube)
open scoped Topology

/-- Equality of the underlying real transformations. -/
def Implements (g : Cube) (y : Point 2) : Prop :=
  ∀ z : Point 2, g.act z = (mirror y).motion z

theorem implements_axis (i : Fin 3) : Implements (Cube.axisReflection i) (axis i) := by
  intro z
  funext j
  rw [Cube.axisReflection_act, mirror_axis]

theorem implements_swap {i j : Fin 3} (hij : i ≠ j) :
    Implements (Cube.exchange i j) (axis j - axis i) := by
  intro z
  have h : UniqueCFT.sqLength (axis j - axis i) = 2 := by
    rw [UniqueCFT.sqLength, sub_dotProduct, dotProduct_sub, dotProduct_sub]
    simp [UniqueCFT.Radial.axis_other hij, UniqueCFT.Radial.axis_other hij.symm]
    norm_num
  rw [mirror_apply, h, dotProduct_sub, UniqueCFT.Radial.dot_axis, UniqueCFT.Radial.dot_axis]
  funext d
  rw [Cube.exchange_act, Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  by_cases hi : d = i
  · subst d
    rw [Equiv.swap_apply_left, UniqueCFT.Radial.axis_self, UniqueCFT.Radial.axis_other hij.symm]
    ring
  by_cases hj : d = j
  · subst d
    rw [Equiv.swap_apply_right, UniqueCFT.Radial.axis_self, UniqueCFT.Radial.axis_other hij]
    ring
  rw [Equiv.swap_apply_of_ne_of_ne hi hj, UniqueCFT.Radial.axis_other (Ne.symm hi),
    UniqueCFT.Radial.axis_other (Ne.symm hj)]
  ring

theorem implements_tilted : Implements Frame.tilted.first (axis 0 + axis 1) := by
  intro z
  have h : UniqueCFT.sqLength (axis 0 + axis 1) = 2 := by
    rw [UniqueCFT.sqLength, add_dotProduct, dotProduct_add, dotProduct_add]
    norm_num [axis, Pi.single_apply]
  rw [mirror_apply, h, dotProduct_add, UniqueCFT.Radial.dot_axis, UniqueCFT.Radial.dot_axis]
  funext d
  fin_cases d <;> norm_num [Frame.first, Cube.act, Cube.sign, axis,
    Pi.single_apply, Equiv.swap_apply_def]

variable {ν : CriticalState} {p : NormalizationTest} {a b : ℕ → ℝ} {μ : FieldLaw}
    {u : ℕ → Ambient ν} {x : Lp ℝ 2 μ.toMeasure} {g : Cube} {y : Point 2}

theorem Implements.field (h : Implements g y) (ν : CriticalState) (p : NormalizationTest)
    {t : ℝ} (ht : 0 < t) (σ : SpinConfiguration) :
    normalizedMagnetization ν p t (σ ∘ g.site) =
      (mirror y).sample (normalizedMagnetization ν p t σ) := by
  have he (ω : TemperedField) : (Cube.action.motion g).rigid.sample ω = (mirror y).sample ω := by
    ext f
    rw [Rigid.sample_apply, Rigid.sample_apply]
    exact congrArg ω (SchwartzMap.ext fun z => by rw [Rigid.pull_apply, Rigid.pull_apply,
      Cube.action_apply, h z])
  change normalizedMagnetization ν p t (fun i => σ ((Cube.action.motion g).site i)) = _
  rw [Cube.action.field ν p g ht σ, Cube.action.sample_inv]
  apply (Cube.action.motion g).rigid.sample.injective
  rw [MeasurableEquiv.apply_symm_apply, he, UniqueCFT.Radial.mirror_sample_twice]

variable (hμ : IsSubsequentialScalingLimit ν p b μ) (r : Realization ν p a μ)
    {S : ℕ → Finset Site} {F : ℕ → SpinConfiguration → ℝ}

theorem weak_reflect (h : WeakReading r u x) (hb : ∀ j, ‖u j‖ ≤ 1)
    (hl : ∀ j, SpinLocal (S j) (F j)) (hu : ∀ j, u j =ᵐ[ν.val.toMeasure] F j)
    (hg : Implements g y) (c : ℝ) (hf : ∀ j σ, F j (σ ∘ g.site) = c * F j σ) :
    reflectLp hμ y x = c • x := by
  have hc : Continuous (mirror y).sample :=
    (ContinuousLinearMap.precomp ℝ (mirror y).pull : TemperedField →L[ℝ] TemperedField).continuous
  exact weak_character r h hb hl hu (fun σ => σ ∘ g.site) (fun {_ _} h => g.spin ν h)
    (mirror y).sample hc ((mirror y).preserving hμ) (reflectLp hμ y)
    (UniqueCFT.Radial.reflectLp_ae hμ y) (UniqueCFT.Radial.reflectLp_twice hμ y)
    (fun j => hg.field ν p (r.limit.1.1 j)) c hf

theorem weak_even (h : WeakReading r u x) (hb : ∀ j, ‖u j‖ ≤ 1)
    (hl : ∀ j, SpinLocal (S j) (F j)) (hu : ∀ j, u j =ᵐ[ν.val.toMeasure] F j)
    (hf : ∀ j σ, F j (fun i => !σ i) = F j σ) : spinLp hμ x = x := by
  simpa only [one_smul] using
    weak_character r h hb hl hu (fun σ i => !σ i) (fun {_ _} h => h.integral_reversal ν)
      (fun ω => -ω) continuous_neg (UniqueCFT.Radial.neg_preserving hμ)
      (spinLp hμ) (UniqueCFT.Radial.spinLp_ae hμ) (UniqueCFT.Radial.spinLp_twice hμ)
      (fun j => UniqueCFT.Radial.Gap.spin_field ν p (a j)) 1 (by simpa only [one_mul] using hf)

end StressTensor.Mirror
end
