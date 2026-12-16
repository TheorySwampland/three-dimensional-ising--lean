module

public import UniqueCFT.Conformal.Diamond.Polarization
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Polarizing a single time axis. No cone generator is assumed.
Two finite nested diamonds determine the intercept and the entire
inverse-length dependence on a common dense domain. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open Filter QFTInfra.Foundation
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {D : Submodule ℂ E} {L : ℝ} {K : ℝ → ℝ → symmetricPart D}

/-- The two cap formulas on a single axis, for diagonal matrix elements. -/
def CapLine (L : ℝ) (K : ℝ → ℝ → symmetricPart D) : Prop :=
  ∀ ξ : D, ∃ (p : ℝ) (q : ℝ → ℝ),
    Geometry.Cone.AxisHeights L p q (fun T t => expectation ξ (K T t))

/-- Restrict a patch of cap readings to a single translated line.
The second argument of the reading is an interval vector. -/
theorem AxisCaps.line {U : Set (Point 2)} {A : Point 2 → Point 2 → symmetricPart D}
    (h : AxisCaps U L A expectation) (x : Point 2) {n : Point 2}
    (hn : n ∈ U) (h₁ : minkowski n n = 1) :
    CapLine L (fun T t => A (x + T • n) (t • n)) :=
  fun ξ => h ξ x n hn h₁

theorem AxisCaps.time_line {U : Set (Point 2)} {A : Point 2 → Point 2 → symmetricPart D}
    (h : AxisCaps U L A expectation) (hu : U ∈ 𝓝 time) :
    CapLine L (fun T t => A (T • time) (t • time)) := by
  simpa only [zero_add] using h.line 0 (mem_of_mem_nhds hu) (by norm_num [minkowski,time])

/-- The candidate generator at the lower endpoint obtained by eliminating
the inverse-length coefficient. -/
def capIntercept (K : ℝ → ℝ → symmetricPart D) (T t : ℝ) :=
  (2:ℝ) • K T (2*t) - K T t

namespace CapLine

variable (h : CapLine L K) (hd : Dense (D : Set E))

include h

theorem base : 0 ≤ L := by
  obtain ⟨_,_,hh⟩ := h 0
  exact hh.base

include hd

/-- Affine interpolation of operators on the common domain. -/
theorem affine (T : ℝ) {t u : ℝ} (ht : L < t) (hu : L < u) :
    K T u = capIntercept K T t + (t/u) • (K T t - capIntercept K T t) := by
  apply separates_expectation hd
  intro ξ
  obtain ⟨p,q,hq⟩ := h ξ
  obtain ⟨b,_,_,ha⟩ := hq.diamond
  have h₀ := h.base.trans_lt ht
  have h₁ := h.base.trans_lt hu
  have h₂ : L < 2*t := by linarith
  simp only [capIntercept, map_add, map_smul, map_sub, smul_eq_mul,
    ha T u hu, ha T t ht, ha T _ h₂]
  field_simp
  ring

theorem interior {R t : ℝ} (hr : L < 2*R) (ht : L < t) :
    K (R/2-R) (2*R) - K (-R/2-R) (2*R) = capIntercept K 0 t := by
  apply separates_expectation hd
  intro ξ
  obtain ⟨_,_,hq⟩ := h ξ
  rw [map_sub, capIntercept, map_sub, map_smul, smul_eq_mul]
  exact hq.interior_difference R t hr ht

/-- The limit is strong after evaluation on any domain vector. No
operator topology on the space of unbounded readings is needed. -/
theorem skew_limit (T : ℝ) {t : ℝ} (ht : L < t) (ξ : D) :
    Tendsto (fun u => skewValue ξ (K T u)) atTop (𝓝 (skewValue ξ (capIntercept K T t))) := by
  have hp : Tendsto (fun u : ℝ => t/u) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hs := (hp.smul_const (skewValue ξ (K T t - capIntercept K T t))).const_add
    (skewValue ξ (capIntercept K T t))
  rw [zero_smul, add_zero] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop L] with u hu
  rw [h.affine hd T ht hu, map_add, map_smul]

theorem intercept_eq (T : ℝ) {t u : ℝ} (ht : L < t) (hu : L < u) :
    capIntercept K T t = capIntercept K T u := by
  apply Subtype.ext
  apply LinearMap.ext
  intro ξ
  exact smul_right_injective E Complex.I_ne_zero
    (tendsto_nhds_unique (h.skew_limit hd T ht ξ) (h.skew_limit hd T hu ξ))

end CapLine
end UniqueCFT.Diamond
end
