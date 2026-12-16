module

public import UniqueCFT.Conformal.Radial.Descendant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! A primary pairs with a translated insertion as at the origin.
Above the primary exponent the pairing vanishes by dilation and
continuity. Below it, differentiating finitely many times reaches that
case, so no analyticity assumption on the inserted vector is necessary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open QFTInfra.Foundation Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)
    {c : Point 2} {u w : Space μ}

structure Primary (d : ℝ) (u : Space μ) : Prop where
  mode : Mode hs d u
  orthogonal : ∀ w : Space μ, Mode hs (d-1) w → ∀ v : Point 2,
    ⟪u,descendant hμ hs (d-1) v w⟫ = 0

private theorem inner_left (u w : Space μ) (b : ℝ) :
    ⟪b • u,w⟫ = b*⟪u,w⟫ := real_inner_smul_left u w b

private theorem inner_right (u w : Space μ) (b : ℝ) :
    ⟪u,b • w⟫ = b*⟪u,w⟫ := real_inner_smul_right u w b

include hμ in
theorem mode_orthogonal (hu : Mode hcf.1 d u) (hw : Mode hcf.1 e w) (hne : d ≠ e) :
    ⟪u,w⟫ = 0 := by
  have he := S_symmetric hμ hcf 1 u w
  rw [hu _ zero_le_one,hw _ zero_le_one,inner_left,inner_right] at he
  have hn : exp (-1*d) ≠ exp (-1*e) := by
    intro h
    exact hne (by linarith only [Real.exp_injective h])
  exact (mul_eq_zero.mp (show (exp (-1*d)-exp (-1*e))*⟪u,w⟫ = 0 by
    rw [sub_mul,he,sub_self])).resolve_left (sub_ne_zero.mpr hn)

theorem Primary.descendant (hu : Primary hμ hcf.1 d u) (hw : Mode hcf.1 e w)
    (v : Point 2) : ⟪u,Radial.descendant hμ hcf.1 e v w⟫ = 0 := by
  by_cases h : d = e+1
  · have he : e = d-1 := by linarith only [h]
    rw [he] at hw ⊢
    exact hu.orthogonal w hw v
  exact mode_orthogonal hμ hcf hu.mode (descendant_mode hμ hcf hw v) h

theorem mode_high (hu : Mode hcf.1 d u) (hw : Mode hcf.1 e w) (hc : radius c < 1)
    (he : d < e) : ⟪u,fieldAt hμ hcf.1 e w c⟫ = 0 := by
  have ht : Tendsto (fun t : ℝ => exp (-((e-d)*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop (sub_pos.mpr he))
  have hv := (fieldAt_line_smooth hμ hcf hw c).continuousAt.tendsto.comp
    Real.tendsto_exp_neg_atTop_nhds_zero
  have hl := ht.mul ((innerSL ℝ u).continuous.continuousAt.tendsto.comp hv)
  rw [zero_mul] at hl
  refine tendsto_nhds_unique_of_eventuallyEq tendsto_const_nhds hl ?_
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht'
  have h := S_symmetric hμ hcf t u (fieldAt hμ hcf.1 e w c)
  rw [hu _ ht',fieldAt_scale hμ hcf hw hc ht',inner_left,inner_right] at h
  change ⟪u,fieldAt hμ hcf.1 e w c⟫ =
    exp (-((e-d)*t)) * ⟪u,fieldAt hμ hcf.1 e w (exp (-t) • c)⟫
  apply mul_left_cancel₀ (exp_pos (-t*d)).ne'
  rw [h,← mul_assoc,← Real.exp_add,show -t*d + -((e-d)*t) = -t*e by ring]

private theorem radial_deriv (hw : Mode hcf.1 e w) (u : Space μ) {s : ℝ}
    (hc : radius (s • c) < 1) :
    HasDerivAt (fun t : ℝ => ⟪u,fieldAt hμ hcf.1 e w (t • c)⟫)
      ⟪u,fieldAt hμ hcf.1 (e+1) (descendant hμ hcf.1 e c w) (s • c)⟫ s := by
  have h := (fieldAt_derivative hμ hcf hw hc c).scomp_of_eq s
    ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
  rw [one_smul] at h
  refine ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq ?_
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply,innerSL_apply_apply,sub_smul,add_sub_cancel]

private theorem radius_segment (hc : radius c < 1) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) :
    radius (s • c) < 1 := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h,zero_smul]
    simp [radius_is_norm]
  · rw [radius_scale h]
    exact (mul_le_of_le_one_left (Real.sqrt_nonneg _) hs.2).trans_lt hc

private theorem primary_induction (hu : Primary hμ hcf.1 d u)
    (n : ℕ) (hw : Mode hcf.1 e w) (hn : d < e+n) (hc : radius c < 1) :
    ⟪u,fieldAt hμ hcf.1 e w c⟫ = ⟪u,w⟫ := by
  induction n generalizing e w c with
  | zero =>
    have he : d < e := by simpa using hn
    rw [mode_high hμ hcf hu.mode hw hc he,mode_orthogonal hμ hcf hu.mode hw he.ne]
  | succ n ih =>
    let f := fun t : ℝ => ⟪u,fieldAt hμ hcf.1 e w (t • c)⟫
    have hz (s : ℝ) (h : s ∈ Icc (0:ℝ) 1) : HasDerivAt f 0 s := by
      have hr := radius_segment hc h
      have hs := radial_deriv hμ hcf hw u hr
      have he : d < e+1+(n:ℝ) := by rw [Nat.cast_succ] at hn; linarith only [hn]
      rw [ih (descendant_mode hμ hcf hw c) he hr,Primary.descendant hμ hcf hu hw c] at hs
      exact hs
    have hcont : ContinuousOn f (Icc (0:ℝ) 1) :=
      fun s h => (hz s h).continuousAt.continuousWithinAt
    have h := constant_of_has_deriv_right_zero hcont
      (fun s hs => (hz s (mem_Icc_of_Ico hs)).hasDerivWithinAt) 1 (right_mem_Icc.mpr zero_le_one)
    simpa only [f,zero_smul,one_smul,fieldAt_zero] using h

theorem Primary.pair (hu : Primary hμ hcf.1 d u) (hw : Mode hcf.1 e w)
    (hc : radius c < 1) : ⟪u,fieldAt hμ hcf.1 e w c⟫ = ⟪u,w⟫ := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d-e)
  exact primary_induction hμ hcf hu n hw (by linarith only [hn]) hc

end UniqueCFT.Radial
end
