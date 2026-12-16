module

public import UniqueCFT.Conformal.Pressure.Cost.Limit

/-! Real-axis rescaling of a translation rescales its positive generator
form. The statement also covers the zero motion and infinite energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open Diamond.Domain Geometry.Wedge Filter
open scoped Topology ENNReal InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : TubeAxis H} {U V : Flow (Motion H)} {a : ℝ}

theorem cost_fixed {x : H} (h : ∀ t : ℝ, A.act t x = x) : cost A x = 0 := by
  have hc : UpperBound (fun _ : ℂ => x) ‖x‖ :=
    ⟨differentiableOn_const _, continuousOn_const, fun _ _ => le_rfl⟩
  apply le_antisymm _ bot_le
  apply iSup_le
  intro u
  apply iSup_le
  intro hu
  have he := (A.upper x).unique hc h (show 0 ≤ (vertical u).im by simpa using hu.le)
  rw [he, show (⟪x,x⟫_ℂ).re = ‖x‖^2 from inner_self_eq_norm_sq (𝕜 := ℂ) _, sub_self,
    zero_div, ENNReal.ofReal_zero]
  exact le_rfl

theorem heat_scale (ha : 0 < a)
    (h : ∀ t : ℝ, ∀ x, B.act t x = A.act (a*t : ℝ) x)
    {u : ℝ} (hu : 0 ≤ u) (x : H) :
    heat B u x = heat A (a*u) x := by
  have he := (B.upper x).unique ((A.upper x).scale ha) (fun t => by
    rw [← Complex.ofReal_mul, h]) (show 0 ≤ (vertical u).im by simpa using hu)
  rw [heat, heat, he, vertical, vertical, Complex.ofReal_mul, mul_assoc]

theorem cost_scale (hA : ∀ t : ℝ, ∀ x, A.act t x = U t x)
    (hB : ∀ t : ℝ, ∀ x, B.act t x = V t x) (ha : 0 ≤ a)
    (h : ∀ t : ℝ, ∀ x, B.act t x = A.act (a*t : ℝ) x) (x : H) :
    cost B x = ENNReal.ofReal a * cost A x := by
  rcases ha.eq_or_lt with rfl | ha
  · rw [cost_fixed (A := B), ENNReal.ofReal_zero, zero_mul]
    intro t
    rw [h, zero_mul, hA, U.zero]
    rfl
  have ht : Tendsto (fun u : ℝ => a*u) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · simpa only [mul_zero] using
        (show Tendsto (fun u : ℝ => a*u) (𝓝[>] 0) (𝓝 (a*0)) from
          Tendsto.mul tendsto_const_nhds nhdsWithin_le_nhds)
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact mul_pos ha hu
  apply tendsto_nhds_unique_of_eventuallyEq (rate_tendsto hB x)
    (ENNReal.Tendsto.const_mul ((rate_tendsto hA x).comp ht) (Or.inr ENNReal.ofReal_ne_top))
  filter_upwards [self_mem_nhdsWithin] with u hu
  simp only [Function.comp_apply, rate, loss, heat_scale ha h (show 0 < u from hu).le,
    ← ENNReal.ofReal_mul ha.le, ← mul_div_assoc, mul_div_mul_left _ _ ha.ne']

end UniqueCFT.Entropy.Pressure
end
