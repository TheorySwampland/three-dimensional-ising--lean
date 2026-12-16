module

public import UniqueCFT.Entropy.Kosaki.GermProjection
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-! Pure tensors in the L² space of a pair of independent samples.
Projection onto a closed span of local products acts separately on
the two factors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Set Filter MeasureTheory Submodule
open scoped Topology RealInnerProductSpace

variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {μ : Measure Ω} {ν : Measure Ξ}

theorem product_memLp (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :
    MemLp (fun ω : Ω × Ξ => u ω.1 * v ω.2) 2 (μ.prod ν) := by
  have hm := ((Lp.stronglyMeasurable u).comp_measurable measurable_fst).mul
    ((Lp.stronglyMeasurable v).comp_measurable measurable_snd)
  refine (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr ?_
  simpa only [Pi.mul_apply, Function.comp_apply, mul_pow] using
    (Lp.memLp u).integrable_sq.mul_prod (Lp.memLp v).integrable_sq

def productVector (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) : Lp ℝ 2 (μ.prod ν) :=
  (product_memLp u v).toLp _

theorem productVector_ae (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :
    productVector u v =ᵐ[μ.prod ν] fun ω => u ω.1 * v ω.2 :=
  (product_memLp u v).coeFn_toLp

def productSet (P : Submodule ℝ (Lp ℝ 2 μ)) (Q : Submodule ℝ (Lp ℝ 2 ν)) :
    Set (Lp ℝ 2 (μ.prod ν)) :=
  {w | ∃ u ∈ P, ∃ v ∈ Q, w = productVector u v}

abbrev productSpace (P : Submodule ℝ (Lp ℝ 2 μ)) (Q : Submodule ℝ (Lp ℝ 2 ν)) :=
  (Submodule.span ℝ (productSet P Q)).topologicalClosure

theorem productVector_mem {P : Submodule ℝ (Lp ℝ 2 μ)} {Q : Submodule ℝ (Lp ℝ 2 ν)}
    {u : Lp ℝ 2 μ} {v : Lp ℝ 2 ν} (hu : u ∈ P) (hv : v ∈ Q) :
    productVector u v ∈ productSpace P Q :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨u, hu, v, hv, rfl⟩)

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem productVector_inner (u x : Lp ℝ 2 μ) (v y : Lp ℝ 2 ν) :
    ⟪productVector u v, productVector x y⟫ = ⟪u, x⟫ * ⟪v, y⟫ := by
  rw [L2.inner_def, L2.inner_def u x, L2.inner_def v y, ← integral_prod_mul]
  apply integral_congr_ae
  filter_upwards [productVector_ae u v, productVector_ae x y] with ω h h'
  simp only [Real.inner_apply, h, h']
  ring

theorem productVector_tendsto {u : ℕ → Lp ℝ 2 μ} {v : ℕ → Lp ℝ 2 ν}
    {x : Lp ℝ 2 μ} {y : Lp ℝ 2 ν}
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y)) :
    Tendsto (fun n => productVector (u n) (v n)) atTop (𝓝 (productVector x y)) := by
  have hs : Tendsto (fun n => ‖productVector (u n) (v n) - productVector x y‖ ^ 2)
      atTop (𝓝 0) := by
    simp only [norm_sub_sq_real]
    simp only [← real_inner_self_eq_norm_sq, productVector_inner]
    have h := ((hu.inner (𝕜 := ℝ) hu).mul (hv.inner (𝕜 := ℝ) hv)).sub
      (((hu.inner (𝕜 := ℝ) (tendsto_const_nhds (x := x))).mul
        (hv.inner (𝕜 := ℝ) (tendsto_const_nhds (x := y)))).const_mul 2)
    convert h.add_const (⟪x, x⟫ * ⟪y, y⟫) using 2
    ring
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hs.sqrt

theorem productSpace_project (P : Submodule ℝ (Lp ℝ 2 μ))
    (Q : Submodule ℝ (Lp ℝ 2 ν)) [P.HasOrthogonalProjection] [Q.HasOrthogonalProjection]
    (u : Lp ℝ 2 μ) (v : Lp ℝ 2 ν) :
    (productSpace P Q).starProjection (productVector u v) =
      productVector (P.starProjection u) (Q.starProjection v) := by
  refine eq_starProjection_of_mem_orthogonal
    (productVector_mem (P.starProjection_apply_mem _) (Q.starProjection_apply_mem _)) ?_
  rw [productSpace, orthogonal_closure, mem_orthogonal']
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w h =>
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    have h₁ := starProjection_inner_eq_zero u x hx
    have h₂ := starProjection_inner_eq_zero v y hy
    rw [inner_sub_left, sub_eq_zero] at h₁ h₂
    rw [inner_sub_left, productVector_inner, productVector_inner, h₁, h₂, sub_self]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, zero_add]
  | smul c x _ hx => rw [real_inner_smul_right, hx, mul_zero]

end UniqueCFT.Entropy.Kosaki
end
