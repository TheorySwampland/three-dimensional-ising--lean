module

public import UniqueCFT.Observation.Entropy.Truncation
public import UniqueCFT.Observation.Entropy.UpperLimit

/-! Whole-domain logarithmic comparison for a fixed observation geometry.
Convergence of the density difference in L², pure-noise log moments and
a second moment for the actual input suffice. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter Topology

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
variable {l : Filter ι} {Γ : ∀ i, Measure (Ω i)} {u v g : ∀ i, Ω i → ℝ}
variable {G U V ε : ℝ}

namespace LimL2Bound

/-- Every positive integer log moment of the difference tends to zero
when the corresponding higher log moments are uniformly bounded. -/
theorem eventually_log_power (h : LimL2Bound l Γ (fun i x => v i x - u i x) 0)
    (m : ℕ) (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i)) (hg : ∀ᶠ i in l, IsDensity (Γ i) (g i))
    (hU : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (u i x)) ((m + 1) * 2 + 2) U)
    (hV : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (v i x)) ((m + 1) * 2 + 2) V)
    (hG : ∀ᶠ i in l, RpowBound (Γ i) (g i) 2 G) (hε : 0 < ε) :
    ∀ᶠ i in l, AbsMomentBound (densityMeasure (Γ i) (g i))
      (fun x => Real.log (v i x) - Real.log (u i x)) (m + 1) ε := by
  let K := G + ((2 : ℝ) ^ (m + 1)) ^ 2 * (U + V)
  have htail : Tendsto (fun R : ℝ => R⁻¹ * K) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_inv_atTop_zero.mul_const K)
  obtain ⟨R, hR, hR'⟩ := ((eventually_gt_atTop 0).and
    (htail.eventually (gt_mem_nhds hε))).exists
  have hc : Continuous (fun d : ℝ => R⁻¹ * K + logBoxCost m R * d ^ 2) := by fun_prop
  have hd : ∀ᶠ d in 𝓝[>] (0 : ℝ), R⁻¹ * K + logBoxCost m R * d ^ 2 < ε :=
    hc.continuousWithinAt.eventually (gt_mem_nhds (by simpa using hR'))
  obtain ⟨d, hd₀, hd'⟩ := (eventually_mem_nhdsWithin.and hd).exists
  filter_upwards [hu, hv, hg, hU, hV, hG, h d hd₀] with i hui hvi hgi hUi hVi hGi hi
  exact (AbsMomentBound.log_change m hR hui hvi hgi hUi hVi hGi hi).mono hd'.le

/-- Integral formulation of the preceding convergence, under an arbitrary
input satisfying the same second moment bound. -/
theorem tendsto_log_power (h : LimL2Bound l Γ (fun i x => v i x - u i x) 0)
    (m : ℕ) (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i)) (hg : ∀ᶠ i in l, IsDensity (Γ i) (g i))
    (hU : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (u i x)) ((m + 1) * 2 + 2) U)
    (hV : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (v i x)) ((m + 1) * 2 + 2) V)
    (hG : ∀ᶠ i in l, RpowBound (Γ i) (g i) 2 G) :
    Tendsto (fun i => ∫ x, |Real.log (v i x) - Real.log (u i x)| ^ (m + 1)
      ∂densityMeasure (Γ i) (g i)) l (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le
      (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)
  · intro b hb
    obtain ⟨ε, hε, he⟩ := exists_between hb
    filter_upwards [h.eventually_log_power m hu hv hg hU hV hG hε] with i hi
    exact hi.integral_le.trans_lt he

/-- Sixth moments of the two log densities are sufficient for the L²
form used in comparison of rotated observation models. -/
theorem global_log_zero (h : LimL2Bound l Γ (fun i x => v i x - u i x) 0)
    (hu : ∀ᶠ i in l, IsDensity (Γ i) (u i))
    (hv : ∀ᶠ i in l, IsDensity (Γ i) (v i)) (hg : ∀ᶠ i in l, IsDensity (Γ i) (g i))
    (hU : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (u i x)) 6 U)
    (hV : ∀ᶠ i in l, AbsMomentBound (Γ i) (fun x => Real.log (v i x)) 6 V)
    (hG : ∀ᶠ i in l, RpowBound (Γ i) (g i) 2 G) :
    LimL2Bound l (fun i => densityMeasure (Γ i) (g i))
      (fun i x => Real.log (v i x) - Real.log (u i x)) 0 := by
  intro B hB
  filter_upwards [h.eventually_log_power 1 hu hv hg hU hV hG (pow_pos hB 2)] with i hi
  have hm := hi.measurable.aestronglyMeasurable
  have h₁ := hi.integrable
  have h₂ := hi.integral_le
  simp only [show 1 + 1 = (2 : ℕ) by rfl, sq_abs] at h₁ h₂
  exact L2Bound.of_integral_le ((memLp_two_iff_integrable_sq hm).mpr h₁) hB.le h₂

end LimL2Bound
end UniqueCFT.Observation
end
