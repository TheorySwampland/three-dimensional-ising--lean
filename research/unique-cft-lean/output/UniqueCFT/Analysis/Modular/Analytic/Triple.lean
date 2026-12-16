module

public import UniqueCFT.Analysis.Modular.Analytic.Basic
public import UniqueCFT.Analysis.Modular.Analytic.Strong
public import UniqueCFT.Analysis.Modular.Periodic.Rigidity
import Mathlib.Tactic.Ring

/-! Simultaneous translation of three modular parameters. Cyclicity
extends analyticity to every vector. The KMS identities give period one,
and only the middle operator contributes to the exponential growth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.AnalyticFamily

open Filter Topology
open scoped Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {M : VonNeumannAlgebra E} {Ω : E} {A B C : ℂ → E →L[ℂ] E}

/-- On a norm ball both the real and imaginary coordinates are bounded. -/
theorem locallyBounded (hA : AnalyticFamily M Ω A) : LocallyBoundedOp A := by
  intro z
  let r := ‖z‖ + 1
  have hr : ‖z‖ < r := lt_add_one _
  obtain ⟨D, hD, hb⟩ := hA.bound r ((norm_nonneg _).trans hr.le)
  refine ⟨D * Real.exp (π * r), mul_pos hD (Real.exp_pos _), ?_⟩
  filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hr)] with w hw
  refine (hb w ((Complex.abs_re_le_norm _).trans (le_of_lt hw))).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans (le_of_lt hw)) Real.pi_pos.le))
      hD.le

/-- Commuting a fixed operator past the orbit proves entire dependence
on a dense set of vectors. Local operator bounds extend it by continuity. -/
theorem strong (h : Cyclic M.commutant Ω) (hA : AnalyticFamily M Ω A)
    (x : E) : Differentiable ℂ (fun z => A z x) := by
  apply hA.locallyBounded.differentiable h _ x
  rintro _ ⟨Y, rfl⟩
  have he : (fun z => A z (Y.val Ω)) = Y.val ∘ (fun z => A z Ω) := by
    funext z
    change A z (Y.val Ω) = Y.val (A z Ω)
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp,
      VonNeumannAlgebra.mem_commutant_iff.mp Y.property _ (hA.mem z)]
  rw [he]
  exact Y.val.differentiable.comp hA.vacuum

/-- Evaluation along any entire vector family. -/
theorem apply (h : Cyclic M.commutant Ω) (hA : AnalyticFamily M Ω A)
    {u : ℂ → E} (hu : Differentiable ℂ u) : Differentiable ℂ (fun z => A z (u z)) :=
  hA.locallyBounded.differentiable_apply (hA.strong h) hu

theorem triple_periodic (hA : AnalyticFamily M Ω A) (hB : AnalyticFamily M Ω B)
    (hC : AnalyticFamily M Ω C) :
    Function.Periodic (fun z => inner ℂ Ω (A z (B z (C z Ω)))) 1 := by
  intro z
  have h₁ := hA.kms z _ (mul_mem (hB.mem z) (hC.mem z))
  have h₂ := hB.kms z _ (mul_mem (hC.mem z) (hA.mem (z + 1)))
  have h₃ := hC.kms z _ (mul_mem (hA.mem (z + 1)) (hB.mem (z + 1)))
  simp only [mul_apply_eq_comp] at h₁ h₂ h₃
  exact (h₁.trans (h₂.trans h₃)).symm

theorem triple_bound (hA : AnalyticFamily M Ω A) (hB : AnalyticFamily M Ω B)
    (hC : AnalyticFamily M Ω C) :
    ∃ D : ℝ, 0 < D ∧ ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 1 →
      ‖inner ℂ Ω (A z (B z (C z Ω)))‖ ≤ D * Real.exp (π * |z.im|) := by
  obtain ⟨a, ha, hu⟩ := hA.right 1 zero_le_one
  obtain ⟨b, hb, hv⟩ := hB.bound 1 zero_le_one
  obtain ⟨c, hc, hw⟩ := hC.left 1 zero_le_one
  refine ⟨a * b * c, mul_pos (mul_pos ha hb) hc, fun z hl hr => ?_⟩
  have hz : |z.re| ≤ 1 := by rwa [abs_of_nonneg hl]
  rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint]
  calc
    _ ≤ ‖star (A z) Ω‖ * ‖B z (C z Ω)‖ := norm_inner_le_norm _ _
    _ ≤ a * ((b * Real.exp (π * |z.im|)) * c) := by
      refine mul_le_mul (hu z hz) ?_ (norm_nonneg _) ha.le
      exact ((B z).le_opNorm _).trans
        (mul_le_mul (hv z hz) (hw z hz) (norm_nonneg _) (mul_pos hb (Real.exp_pos _)).le)
    _ = _ := by ring

/-- The vacuum expectation of a triple is constant under a common
complex translation. -/
theorem triple (h : Cyclic M.commutant Ω) (hA : AnalyticFamily M Ω A)
    (hB : AnalyticFamily M Ω B) (hC : AnalyticFamily M Ω C) (z : ℂ) :
    inner ℂ Ω (A z (B z (C z Ω))) = inner ℂ Ω (A 0 (B 0 (C 0 Ω))) := by
  obtain ⟨_, hd, hb⟩ := hA.triple_bound hB hC
  have he : Differentiable ℂ (fun z => inner ℂ Ω (A z (B z (C z Ω)))) :=
    (innerSL ℂ Ω).differentiable.comp (hA.apply h (hB.apply h hC.vacuum))
  exact periodic_rigidity he (hA.triple_periodic hB hC) hd hb z

end UniqueCFT.Modular.AnalyticFamily
end
