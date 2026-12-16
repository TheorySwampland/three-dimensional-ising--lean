module

public import UniqueCFT.Entropy.Pressure.Ray
import Mathlib.Tactic.Linarith

/-!
# Additivity of finite-detector pressure

The common purification set gives superadditivity. The mixed finite
difference gives the reverse inequality upon taking right limits. Neither
argument uses a minimizing vector or finiteness of the two pressures.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Geometry.Wedge Set Filter Topology
open scoped ENNReal

variable {J : Profile → ℝ} {p : Profile → Profile → ℝ≥0∞} {f g h : Profile}

namespace Variation

variable (v : Variation J p)

include v

theorem rate_nonneg (hg : Direction g) (hf : Direction f) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ (J g - J (g+s • f))/s :=
  div_nonneg (sub_nonneg.mpr
    (v.anti hg (hg.add (hf.scale hs)) (le_add_of_nonneg_right (hf.scale hs).nonneg))) hs

theorem subadd (hg : Direction g) (hf : Direction f) (hh : Direction h) :
    p g (f+h) ≤ p g f + p g h := by
  apply le_of_tendsto_of_tendsto (v.limit hg (hf.add hh)) ((v.limit hg hf).add (v.limit hg hh))
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hm := v.mixed hg (hf.scale hs.le) (hh.scale hs.le)
  change secantRate J g (f+h) s ≤ secantRate J g f s + secantRate J g h s
  rw [secantRate, secantRate, secantRate, ← ENNReal.ofReal_add (v.rate_nonneg hg hf hs.le)
    (v.rate_nonneg hg hh hs.le), ← add_div, smul_add, ← add_assoc]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ hs.le
  linarith only [hm]

theorem mono (hg : Direction g) (hf : Direction f) (hh : Direction h) (hle : f ≤ h) :
    p g f ≤ p g h := by
  apply le_of_tendsto_of_tendsto (v.limit hg hf) (v.limit hg hh)
  filter_upwards [self_mem_nhdsWithin] with s hs
  change 0 < s at hs
  have hm := v.anti (hg.add (hf.scale hs.le)) (hg.add (hh.scale hs.le))
    (add_le_add_right (show s • f ≤ s • h from fun x => mul_le_mul_of_nonneg_left (hle x) hs.le) g)
  exact ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (sub_le_sub_left hm (J g)) hs.le)

theorem zero (hg : Direction g) : p g 0 = 0 := by
  apply tendsto_nhds_unique (v.limit hg Direction.zero)
  unfold secantRate
  simp only [smul_zero, add_zero, sub_self, zero_div, ENNReal.ofReal_zero]
  exact tendsto_const_nhds

theorem scale (hg : Direction g) (hf : Direction f) {a : ℝ} (ha : 0 ≤ a) :
    p g (a • f) = ENNReal.ofReal a * p g f := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [zero_smul, ENNReal.ofReal_zero, zero_mul, v.zero hg]
  have ht : Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [zero_mul] using
        (show Tendsto (fun t : ℝ => t*a) (𝓝[>] 0) (𝓝 (0*a)) from
          Tendsto.mul nhdsWithin_le_nhds tendsto_const_nhds)
    · filter_upwards [self_mem_nhdsWithin] with t ht'
      exact mul_pos ht' ha
  refine tendsto_nhds_unique_of_eventuallyEq (v.limit hg (hf.scale ha.le))
    (ENNReal.Tendsto.const_mul ((v.limit hg hf).comp ht) (Or.inr ENNReal.ofReal_ne_top)) ?_
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply, secantRate, smul_smul, ← ENNReal.ofReal_mul ha.le,
      ← mul_div_assoc, mul_comm t a, mul_div_mul_left _ _ ha.ne']

end Variation

theorem envelope_add {E : Type*} {cover : Profile → Set E} {energy : Profile → E → ℝ≥0∞}
    (v : Variation J (envelope cover energy)) (hg : Direction g) (hf : Direction f)
    (hh : Direction h) (he : ∀ x ∈ cover g, energy (f+h) x = energy f x + energy h x) :
    envelope cover energy g (f+h) = envelope cover energy g f + envelope cover energy g h :=
  le_antisymm (v.subadd hg hf hh) (envelope_superadd he)

end UniqueCFT.Entropy.Pressure
end
