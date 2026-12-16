module

public import UniqueCFT.Conformal.Diamond.Reading
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! The small-window error in acting with the special generator.
The two energy estimates have different scaling degrees and both
contribute exactly one positive power 1−Δ. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Reading

open Filter
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : Reading E} {C B c h Δ : ℝ}

theorem origin_bound (hc : 0 < c) (hh : 0 < h)
    (hp : ‖r.P time‖ ≤ C * h ^ (-1 - Δ))
    (hk : ‖centered r.K (c*h) 0‖ ≤ B * h ^ (-Δ)) :
    ‖r.origin (c*h)‖ ≤ (c^2/2 * C + c * B) * h ^ (1-Δ) := by
  have he : h ^ (1-Δ) = h^2 * h ^ (-1-Δ) := by
    rw [← Real.rpow_two, ← Real.rpow_add hh]
    congr 1
    ring
  have he' : h ^ (1-Δ) = h * h ^ (-Δ) := by
    rw [sub_eq_add_neg, Real.rpow_add hh, Real.rpow_one]
  unfold origin generator
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < (c*h)^2 / 2), abs_of_pos (mul_pos hc hh)]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ (c*h)^2 / 2))
    (mul_le_mul_of_nonneg_left hk (mul_pos hc hh).le)).trans_eq ?_
  rw [add_mul]
  congr 1
  · rw [he]; ring
  · rw [he']; ring

/-- A finite-radius expression for the generator goes to zero on
a shrinking window, even though the individual field vector may diverge. -/
theorem tendsto_origin {u : ℝ → Reading E} (hΔ : Δ < 1) (hc : 0 < c)
    (hp : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖(u h).P time‖ ≤ C * h ^ (-1 - Δ))
    (hk : ∀ᶠ h : ℝ in 𝓝[>] 0, ‖centered (u h).K (c*h) 0‖ ≤ B * h ^ (-Δ)) :
    Tendsto (fun h => (u h).origin (c*h)) (𝓝[>] 0) (𝓝 0) := by
  have hs := sub_pos.mpr hΔ
  have ht : Tendsto (fun h : ℝ => h ^ (1-Δ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const hs.le).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (g := fun h => (c^2/2 * C + c * B) * h ^ (1-Δ))
  · filter_upwards [self_mem_nhdsWithin, hp, hk] with h (hh : 0 < h) hp' hk'
    exact origin_bound hc hh hp' hk'
  · simpa only [mul_zero] using ht.const_mul (c^2/2 * C + c * B)

end UniqueCFT.Diamond.Reading
end
