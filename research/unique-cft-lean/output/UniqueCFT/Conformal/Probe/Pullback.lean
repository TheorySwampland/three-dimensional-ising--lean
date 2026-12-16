module

public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod

/-! Passing a square integral bound through an injective change of
variables. Products with an arbitrary exterior law have the very same
constant. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open MeasureTheory Set Filter

variable {X Y B : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace B]
  {μ : Measure X} {ν : Measure Y} {T : X → Y} {J : ℝ}

/-- A pushforward bound in the direction needed to estimate the pullback
of a measured function. -/
structure Pullback (μ : Measure X) (ν : Measure Y) (T : X → Y) (J : ℝ) : Prop where
  nonneg : 0 ≤ J
  measurable : Measurable T
  map_le : μ.map T ≤ ENNReal.ofReal J • ν

namespace Pullback

theorem square (h : Pullback μ ν T J) {f : Y → ℝ} (hf : MemLp f 2 ν) :
    MemLp (fun x => f (T x)) 2 μ ∧
      (∫ x, f (T x) ^ 2 ∂μ) ≤ J * ∫ y, f y ^ 2 ∂ν := by
  have hs := hf.smul_measure (c := ENNReal.ofReal J) ENNReal.ofReal_ne_top
  have hi := hs.mono_measure h.map_le
  refine ⟨hi.comp_of_map h.measurable.aemeasurable, ?_⟩
  rw [← integral_map h.measurable.aemeasurable hi.integrable_sq.aestronglyMeasurable]
  refine (integral_mono_measure h.map_le (ae_of_all _ fun x => sq_nonneg (f x))
    hs.integrable_sq).trans_eq ?_
  rw [integral_smul_measure, ENNReal.toReal_ofReal h.nonneg, smul_eq_mul]

theorem prod_left [SFinite μ] [SFinite ν] (h : Pullback μ ν T J) (ρ : Measure B) :
    Pullback (ρ.prod μ) (ρ.prod ν) (fun z => (z.1, T z.2)) J := by
  refine ⟨h.nonneg, measurable_fst.prodMk (h.measurable.comp measurable_snd), ?_⟩
  change (ρ.prod μ).map (Prod.map id T) ≤ _
  rw [← Measure.map_prod_map _ _ measurable_id h.measurable,
    Measure.map_id, ← Measure.prod_smul_right]
  exact Measure.prod_mono le_rfl h.map_le

theorem mono {κ : Measure X} {ν' : Measure Y} (h : Pullback μ ν T J)
    (hκ : κ ≤ μ) (hν : ν ≤ ν') : Pullback κ ν' T J := by
  refine ⟨h.nonneg, h.measurable, (Measure.map_mono hκ h.measurable).trans
    (h.map_le.trans ?_)⟩
  exact Measure.le_iff.mpr fun s _ => mul_le_mul_right (hν s) _

section Jacobian

variable [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]
  [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure]
  {g : X → X} {g' : X → X →L[ℝ] X} {G U : Set X}

/-- It is enough to have an inverse Jacobian bound on the good set.
In particular neither differentiability nor injectivity at lattice
collisions or outside the spatial window is needed. -/
theorem of_det (hG : MeasurableSet G) (hg : Measurable g) (hi : InjOn g G)
    (hd : ∀ x ∈ G, HasFDerivWithinAt g (g' x) G x) (hm : MapsTo g G U)
    (hJ : 0 ≤ J) (hj : ∀ x ∈ G, 1 ≤ J * |(g' x).det|) :
    Pullback (μ.restrict G) (μ.restrict U) g J := by
  let D := fun x => ENNReal.ofReal |(g' x).det|
  have h₁ : (fun _ => (1 : ENNReal)) ≤ᵐ[μ.restrict G] (ENNReal.ofReal J • D) := by
    filter_upwards [ae_restrict_mem hG] with x hx
    change (1 : ENNReal) ≤ ENNReal.ofReal J * ENNReal.ofReal |(g' x).det|
    rw [← ENNReal.ofReal_mul hJ]
    exact ENNReal.one_le_ofReal.mpr (hj _ hx)
  have h₂ := withDensity_mono h₁
  rw [withDensity_const, one_smul, withDensity_smul' _ _ ENNReal.ofReal_ne_top] at h₂
  have h₃ := Measure.map_mono h₂ hg
  rw [Measure.map_smul _ hg.aemeasurable] at h₃
  have h₄ : ((μ.restrict G).withDensity D).map g = μ.restrict (g '' G) :=
    map_withDensity_abs_det_fderiv_eq_addHaar μ hG.nullMeasurableSet hd hi
  rw [h₄] at h₃
  exact (show Pullback (μ.restrict G) (μ.restrict (g '' G)) g J from ⟨hJ, hg, h₃⟩).mono
    le_rfl (Measure.restrict_mono hm.image_subset le_rfl)

end Jacobian
end Pullback
end UniqueCFT.Probe
end
