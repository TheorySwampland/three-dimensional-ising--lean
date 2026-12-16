module

public import UniqueCFT.Entropy.Pressure.Envelope
public import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.NNReal
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp

/-!
# Identification of the translation-invariant pressure

Restriction to nonnegative continuous compactly supported functions is
a linear map over the nonnegative reals. Its Riesz measure is invariant
under every horizontal translation. Haar uniqueness then gives a single
finite density, including the case of the zero functional.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge MeasureTheory CompactlySupportedContinuousMap
open scoped ENNReal NNReal CompactlySupported

structure Invariant (p : Profile → ℝ≥0∞) : Prop where
  finite : ∀ {f}, Direction f → HasCompactSupport f → p f ≠ ⊤
  add : ∀ {f h}, Direction f → Direction h → p (f+h) = p f + p h
  scale : ∀ {f t}, Direction f → 0 ≤ t → p (t • f) = ENNReal.ofReal t * p f
  translate : ∀ {f}, Direction f → HasCompactSupport f → ∀ t : ℝ, p (fun x => f (t+x)) = p f

namespace Invariant

variable {p : Profile → ℝ≥0∞}

def realProfile (f : C_c(ℝ, ℝ≥0)) : Profile := fun x => (f x : ℝ)

theorem support (f : C_c(ℝ, ℝ≥0)) : HasCompactSupport (realProfile f) :=
  f.hasCompactSupport.comp_left (g := fun y : ℝ≥0 => (y : ℝ)) rfl

theorem direction (f : C_c(ℝ, ℝ≥0)) : Direction (realProfile f) := by
  have hc : Continuous (realProfile f) := NNReal.continuous_coe.comp f.continuous
  obtain ⟨A,hA⟩ := ((support f).isCompact_range hc).bddAbove
  exact ⟨fun x => (f x).property, hc, ⟨A, fun x => hA (Set.mem_range_self x)⟩⟩

def linear (h : Invariant p) : C_c(ℝ, ℝ≥0) →ₗ[ℝ≥0] ℝ≥0 where
  toFun f := (p (realProfile f)).toNNReal
  map_add' f g := by
    have he : realProfile (f+g) = realProfile f + realProfile g := by
      funext x
      simp [realProfile]
    rw [he, h.add (direction f) (direction g),
      ENNReal.toNNReal_add (h.finite (direction f) (support f)) (h.finite (direction g) (support g))]
  map_smul' t f := by
    have he : realProfile (t • f) = (t : ℝ) • realProfile f := by
      funext x
      simp [realProfile]
    rw [he, h.scale (t := (t : ℝ)) (direction f) t.property, ENNReal.toNNReal_mul,
      ENNReal.ofReal_coe_nnreal, ENNReal.toNNReal_coe]
    rfl

theorem measure_invariant (h : Invariant p) :
    (NNRealRMK.rieszMeasure h.linear).IsAddLeftInvariant := by
  constructor
  intro t
  let μ := NNRealRMK.rieszMeasure h.linear
  have : (μ.map (t+·)).Regular := Measure.Regular.map (Homeomorph.addLeft t)
  change μ.map (t+·) = μ
  apply Measure.ext_of_integral_eq_on_compactlySupported_nnreal
  intro f
  let g := f.comp (Homeomorph.addLeft t).toCocompactMap
  rw [integral_map (by fun_prop) (by fun_prop)]
  change (∫ x, (g x : ℝ) ∂μ) = ∫ x, (f x : ℝ) ∂μ
  rw [NNRealRMK.integral_rieszMeasure, NNRealRMK.integral_rieszMeasure]
  have he : p (realProfile g) = p (realProfile f) :=
    h.translate (direction f) (support f) t
  exact congrArg (fun x : ℝ≥0∞ => (x.toNNReal : ℝ)) he

def density (h : Invariant p) : ℝ≥0 :=
  let _ := h.measure_invariant
  Measure.addHaarScalarFactor (NNRealRMK.rieszMeasure h.linear) volume

theorem eq_integral_nnreal (h : Invariant p) (f : C_c(ℝ, ℝ≥0)) :
    p (realProfile f) = ENNReal.ofReal ((h.density : ℝ) * ∫ x, realProfile f x) := by
  let _ := h.measure_invariant
  have he := Measure.integral_isAddLeftInvariant_eq_smul_of_hasCompactSupport
    (NNRealRMK.rieszMeasure h.linear) volume (direction f).continuous (support f)
  rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul] at he
  change (∫ x, (f x : ℝ) ∂(NNRealRMK.rieszMeasure h.linear)) =
    (h.density : ℝ) * ∫ x, realProfile f x at he
  rw [← he, NNRealRMK.integral_rieszMeasure, ENNReal.ofReal_coe_nnreal]
  exact (ENNReal.coe_toNNReal (h.finite (direction f) (support f))).symm

theorem eq_integral (h : Invariant p) {f : Profile} (hf : Direction f) (hs : HasCompactSupport f) :
    p f = ENNReal.ofReal ((h.density : ℝ) * ∫ x, f x) := by
  let F : C_c(ℝ, ℝ) := ⟨⟨f,hf.continuous⟩,hs⟩
  have he : realProfile F.nnrealPart = f := by
    funext x
    exact Real.coe_toNNReal _ (hf.nonneg x)
  simpa only [he] using h.eq_integral_nnreal F.nnrealPart

end Invariant
end UniqueCFT.Entropy.Pressure
end
