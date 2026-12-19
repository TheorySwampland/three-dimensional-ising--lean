module

public import UniqueCFT.Conformal.Radial.PrimaryPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A converse to the primary transmission identity. An eccentric
ball gives a bounded derivative on the whole radial Hilbert space.
Each test may therefore have its own neighborhood of validity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.PrimaryField

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Radial
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)

theorem eccentric (v : Point 2) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ 3/4 + radius (b • v) ≤ 1 ∧
      b + radius (-(b • v) - b • v) ≤ 3/4 := by
  have hv : 0 ≤ radius v := Real.sqrt_nonneg _
  let b : ℝ := 1/(4*(1+radius v))
  have hb : 0 < b := by unfold b; positivity
  have he : b * (4*(1+radius v)) = 1 := div_mul_cancel₀ _ (by positivity)
  have hn := mul_nonneg hb.le hv
  refine ⟨b,hb,?_,?_,?_⟩
  · linarith only [hn,he]
  · rw [radius_scale hb]
    linarith only [hb,he]
  · rw [radius_sub,show b • v - -(b • v) = (2*b) • v by module, radius_scale (by positivity)]
    linarith only [hb,he]

theorem line_center {b : ℝ} (hb : 0 < b) (v : Point 2) (s : ℝ) :
    b • v + fraction b s • (-(b • v)-b • v) = s • v := by
  have he : fraction b s * (2*b) = b-s := div_mul_cancel₀ _ (by positivity)
  rw [show -(b • v)-b • v = -((2*b) • v) by module,smul_neg,smul_smul,he]
  module

theorem inner_line {b : ℝ} (hb : 0 < b) (hb' : b < 1) (v : Point 2) :
    ∀ᶠ t in 𝓝 (0 : ℝ), 0 < fraction b t*b ∧ fraction b t*b + radius (t • v) ≤ 1 := by
  have hc : Continuous (fun t : ℝ => fraction b t*b + radius (t • v)) := by
    unfold fraction radius
    fun_prop
  have hz : fraction b 0*b + radius ((0:ℝ) • v) < 1 := by
    simp only [fraction_zero hb, zero_smul, radius_is_norm, WithLp.toLp_zero, norm_zero]
    linarith
  filter_upwards [fraction_small hb, (hc.tendsto 0).eventually_le_const hz] with t hq hs
  exact ⟨mul_pos hq.1 hb, hs⟩

/-- Differentiate the compressed ball motion in every input by a
single bounded operator. No differentiability of the input is needed. -/
theorem line_derivative (d : ℝ) (v : Point 2) :
    ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ A : Space μ →L[ℝ] Space μ,
      ∀ x : Space μ, HasDerivAt (fun t : ℝ =>
        ((fraction b t*b)^d)⁻¹ • transmit hμ hcf.1 (t • v) (fraction b t*b) x)
          (A x) 0 := by
  obtain ⟨b,hb,hb',hz,hi⟩ := eccentric v
  let z := b • v
  let B : Space μ →L[ℝ] Space μ := (sphere μ).orthogonalProjectionOnto.comp
    ((unplace hμ hcf.1 z (3/4)).toContinuousLinearMap.comp
      ((place hμ hcf.1 (-z) b).toContinuousLinearMap.comp (sphere μ).subtypeL))
  let T := transmit hμ hcf.1 z (3/4)
  let L := lineAction hcf.1 d b
  have hd : HasDerivAt L (deriv L 0) 0 :=
    ((lineAction_smooth hcf.1 (S_contDiffOn hμ hcf) hb d).differentiableAt
      (by norm_num)).hasDerivAt
  refine ⟨b,hb,hb',T.comp ((deriv L 0).comp B),fun x => ?_⟩
  have ha := hd.clm_apply (hasDerivAt_const (0 : ℝ) (B x))
  rw [map_zero,add_zero] at ha
  refine (T.hasFDerivAt.comp_hasDerivAt 0 ha).congr_of_eventuallyEq ?_
  filter_upwards [fraction_small hb] with t hq
  rw [← line_center hb v t, transmit_around hμ hcf (by norm_num : (0:ℝ) < 3/4) hz hb hi
    hq.1 hq.2, Function.comp_apply]
  simp only [L, lineAction, smul_apply, map_smul]
  rfl

theorem inner_left (u x : Space μ) (r : ℝ) : ⟪r • u,x⟫ = r * ⟪u,x⟫ :=
  real_inner_smul_left u x r

theorem inner_right (u x : Space μ) (r : ℝ) : ⟪u,r • x⟫ = r * ⟪u,x⟫ :=
  real_inner_smul_right u x r

variable {ι : Type*} (X : ι → Space μ) {u : Space μ}

/-- The test set can be a union over arbitrarily many orders. Even
the radius of the neighborhood may depend on the individual test. -/
def Tested (d : ℝ) (u : Space μ) : Prop :=
  ∀ i, ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ q in 𝓝 ((0 : Point 2),r),
    ⟪u,transmit hμ hcf.1 q.1 q.2 (X i)⟫ = q.2 ^ d * ⟪u,X i⟫

variable (ht : ∀ x : Space μ, (∀ i, ⟪X i,x⟫ = 0) → x = 0)

include ht

theorem tested_mode (he : Tested hμ hcf X d u) : Mode hcf.1 d u := by
  apply mode_of_one hμ hcf
  apply sub_eq_zero.mp
  apply ht
  intro i
  have hl : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hh := (he i _ (Real.exp_pos _) hl).self_of_nhds
  dsimp only at hh
  rw [transmit_concentric,Real.log_exp,neg_neg,Real.rpow_def_of_pos (Real.exp_pos _),
    Real.log_exp,neg_one_mul,← S_symmetric hμ hcf] at hh
  rw [real_inner_comm, inner_sub_left, inner_left,hh,sub_self]

theorem primary_of_tested (he : Tested hμ hcf X d u) :
    UniqueCFT.Radial.Primary hμ hcf.1 d u := by
  have hu := tested_mode hμ hcf X ht he
  refine ⟨hu, fun w hw v => ?_⟩
  obtain ⟨b,hb,hb',A,ha⟩ := line_derivative hμ hcf (d-1) v
  have hd : DifferentiableAt ℝ (fun t : ℝ => fraction b t*b) 0 := by
    unfold fraction
    fun_prop
  let α := deriv (fun t : ℝ => fraction b t*b) 0
  have hq : Tendsto (fun t : ℝ => (t • v, fraction b t*b))
      (𝓝 0) (𝓝 ((0 : Point 2), (1/2)*b)) := by
    simpa only [zero_smul, fraction_zero hb] using
      (show Continuous (fun t : ℝ => (t • v, fraction b t*b)) by unfold fraction; fun_prop).tendsto 0
  have hA : A.adjoint u = α • u := by
    apply sub_eq_zero.mp
    apply ht
    intro i
    rw [real_inner_comm,inner_sub_left,ContinuousLinearMap.adjoint_inner_left,
      inner_left,sub_eq_zero]
    have hi := he i (1/2*b) (by positivity) (by linarith)
    have hx := (innerSL ℝ u).hasFDerivAt.comp_hasDerivAt 0 (ha (X i))
    refine hx.unique ((hd.hasDerivAt.mul_const ⟪u,X i⟫).congr_of_eventuallyEq ?_)
    filter_upwards [hq.eventually hi, inner_line hb hb' v] with t hh hp
    change ⟪u, ((fraction b t*b)^(d-1))⁻¹ • transmit hμ hcf.1 (t • v) (fraction b t*b) (X i)⟫ = fraction b t*b * ⟪u,X i⟫
    rw [inner_right,hh]
    rw [Real.rpow_sub_one hp.1.ne', inv_div, ← mul_assoc,
      div_mul_cancel₀ _ (Real.rpow_pos_of_pos hp.1 d).ne']
  have hw' := (fieldAt_line_deriv hμ hcf hw v).unique
    ((ha w).congr_of_eventuallyEq (by
      filter_upwards [inner_line hb hb' v] with t hp
      exact fieldAt_eq hμ hcf hw hp.1 hp.2))
  rw [hw',← ContinuousLinearMap.adjoint_inner_left,hA,inner_left,
    mode_orthogonal hμ hcf hu hw (by linarith),mul_zero]

end StressTensor.IsingIII.PrimaryField
end

set_option pp.proofs true

#check @StressTensor.IsingIII.PrimaryField.eccentric
#check @StressTensor.IsingIII.PrimaryField.line_center
#check @StressTensor.IsingIII.PrimaryField.inner_line
#check @StressTensor.IsingIII.PrimaryField.line_derivative
#check @StressTensor.IsingIII.PrimaryField.Tested
#check @StressTensor.IsingIII.PrimaryField.tested_mode
#check @StressTensor.IsingIII.PrimaryField.primary_of_tested
#check @StressTensor.IsingIII.PrimaryField.inner_left
#check @StressTensor.IsingIII.PrimaryField.inner_right

#print axioms StressTensor.IsingIII.PrimaryField.eccentric
#print axioms StressTensor.IsingIII.PrimaryField.line_center
#print axioms StressTensor.IsingIII.PrimaryField.inner_line
#print axioms StressTensor.IsingIII.PrimaryField.line_derivative
#print axioms StressTensor.IsingIII.PrimaryField.Tested
#print axioms StressTensor.IsingIII.PrimaryField.tested_mode
#print axioms StressTensor.IsingIII.PrimaryField.primary_of_tested
#print axioms StressTensor.IsingIII.PrimaryField.inner_left
#print axioms StressTensor.IsingIII.PrimaryField.inner_right
