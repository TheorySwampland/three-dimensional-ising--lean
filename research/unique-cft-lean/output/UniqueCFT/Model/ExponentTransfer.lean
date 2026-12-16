module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Transfer of sliding powers to an exponent of regular variation.
A probe need only be comparable to the original observable at inverse
mesh radii. The ratio of those observables need not have a limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Filter
open scoped Topology

private theorem exponent_le_of_rpow_le {u v C : ℝ}
    (h : ∀ x : ℝ, 1 ≤ x → x ^ u ≤ C * x ^ v) : u ≤ v := by
  by_contra! he
  obtain ⟨x, hx, hlt⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((tendsto_rpow_atTop (sub_pos.mpr he)).eventually (eventually_gt_atTop C))).exists
  have hx' := zero_lt_one.trans_le hx
  apply hlt.not_ge
  rw [Real.rpow_sub hx', div_le_iff₀ (Real.rpow_pos_of_pos hx' _)]
  exact h x hx

private theorem ratio_comparison {a b c d C : ℝ}
    (hC : 0 < C) (ha : a ≤ C * b) (hd : d ≤ C * c)
    (hb : 0 < b) (hc : 0 < c) (hdp : 0 < d) :
    a / c ≤ C ^ 2 * (b / d) := by
  rw [← mul_div_assoc, div_le_div_iff₀ hc hdp]
  calc
    a * d ≤ (C * b) * (C * c) := mul_le_mul ha hd hdp.le (by positivity)
    _ = C ^ 2 * b * c := by ring

/-- Compare a regularly varying probe at mesh zero with an observable
satisfying two-sided power estimates at increasing radii. -/
theorem exponent_between_sliding_powers {q Z : ℝ → ℝ} {A C α γ Δ : ℝ}
    (hA : 0 < A) (hC : 0 < C)
    (hcomp : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < Z a ∧
      q (1/a) ≤ C * Z a ∧ Z a ≤ C * q (1/a))
    (hsl : ∀ r R : ℝ, 1 ≤ r → r ≤ R →
      A⁻¹ * (r/R) ^ γ ≤ q R / q r ∧ q R / q r ≤ A * (r/R) ^ α)
    (hΔ : ∀ r : ℝ, 0 < r → Tendsto (fun a => Z (r * a) / Z a) (𝓝[>] 0) (𝓝 (r ^ Δ))) :
    α ≤ Δ ∧ Δ ≤ γ := by
  have hb (t : ℝ) (ht : 1 ≤ t) :
      t ^ (-γ) ≤ A * C ^ 2 * t ^ (-Δ) ∧ t ^ (-Δ) ≤ C ^ 2 * A * t ^ (-α) := by
    have ht' := zero_lt_one.trans_le ht
    have ht'' := inv_pos.mpr ht'
    have hm : Tendsto (fun a => t⁻¹ * a) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa using (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from
          nhdsWithin_le_nhds).const_mul t⁻¹
      · filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
        exact mul_pos ht'' ha
    have he : ∀ᶠ a in 𝓝[>] (0 : ℝ),
        (t⁻¹) ^ γ ≤ A * C ^ 2 * (Z (t⁻¹ * a) / Z a) ∧
        Z (t⁻¹ * a) / Z a ≤ C ^ 2 * A * (t⁻¹) ^ α := by
      have hu : ∀ᶠ a in 𝓝[>] (0 : ℝ), a < 1 :=
        eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)
      filter_upwards [self_mem_nhdsWithin, hu, hcomp, hm.eventually hcomp]
        with a (ha : 0 < a) ha' ⟨hz, hqz, hzq⟩ ⟨hz', hqz', hzq'⟩
      have hq := pos_of_mul_pos_right (hz.trans_le hzq) hC.le
      have hq' := pos_of_mul_pos_right (hz'.trans_le hzq') hC.le
      have hab := mul_le_of_le_one_left ha.le (inv_le_one_of_one_le₀ ht)
      have ha'' := mul_pos ht'' ha
      obtain ⟨hl, hu'⟩ := hsl (1 / a) (1 / (t⁻¹ * a)) ((one_le_div ha).mpr ha'.le)
        (one_div_le_one_div_of_le ha'' hab)
      have hid : 1 / a / (1 / (t⁻¹ * a)) = t⁻¹ := by field_simp
      rw [hid, inv_mul_le_iff₀ hA] at hl
      rw [hid] at hu'
      rw [mul_assoc A, mul_assoc (C ^ 2)]
      exact ⟨hl.trans (mul_le_mul_of_nonneg_left
        (ratio_comparison hC hqz' hzq hz' hq hz) hA.le),
        (ratio_comparison hC hzq' hqz hq' hz hq).trans
          (mul_le_mul_of_nonneg_left hu' (sq_nonneg C))⟩
    have hv := hΔ t⁻¹ ht''
    have hl := ge_of_tendsto (hv.const_mul (A * C ^ 2)) (he.mono fun _ ha => ha.1)
    have hu := le_of_tendsto hv (he.mono fun _ ha => ha.2)
    simpa only [Real.rpow_neg ht'.le, Real.inv_rpow ht'.le] using And.intro hl hu
  exact ⟨neg_le_neg_iff.mp (exponent_le_of_rpow_le fun t ht => (hb t ht).2),
    neg_le_neg_iff.mp (exponent_le_of_rpow_le fun t ht => (hb t ht).1)⟩

end UniqueCFT
end
