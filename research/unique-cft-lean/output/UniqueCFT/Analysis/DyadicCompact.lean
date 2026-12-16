module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Instances.RealVectorSpace

/-! A strict drop on each subsequential profile gives a uniform drop at
all sufficiently large radii. Both observations may share an arbitrary
nonnegative sequence of normalizing denominators. -/

@[expose] public section
namespace UniqueCFT.Dyadic

open Filter
open scoped Topology

/-- If every sequence of diverging radii admits a common normalization
and a subsequence with a strict two-scale inequality in the limit, the
inequality holds with a uniform margin on a tail. -/
theorem contraction_of_subsequences {u v : ℝ → ℝ}
    (h : ∀ x : ℕ → ℝ, (∀ j, 0 < x j) → Tendsto x atTop atTop →
      ∃ (k : ℕ → ℕ) (z : ℕ → ℝ) (a b : ℝ), Tendsto k atTop atTop ∧ (∀ j, 0 ≤ z j) ∧
        Tendsto (fun j => u (x (k j)) / z j) atTop (𝓝 a) ∧
        Tendsto (fun j => v (x (k j)) / z j) atTop (𝓝 b) ∧ b < a) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ᶠ x in atTop, v x ≤ θ * u x := by
  by_contra hfail
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  let t := fun j => 1 - ε j
  have ht : Tendsto t atTop (𝓝 1) := by
    simpa only [t, sub_zero] using hε.const_sub 1
  have hbad (j : ℕ) : ∃ x : ℝ, j + 1 ≤ x ∧ t j * u x < v x := by
    have hf : ∃ᶠ x in atTop, ¬ v x ≤ t j * u x :=
      not_eventually.mp fun hh => hfail ⟨t j, sub_lt_self _ (hp j), hh⟩
    obtain ⟨x, hx, hge⟩ := (hf.and_eventually (eventually_ge_atTop ((j : ℝ) + 1))).exists
    exact ⟨x, hge, not_le.mp hx⟩
  choose x hx hcontra using hbad
  have hx0 (j) : 0 < x j := lt_of_lt_of_le (by positivity) (hx j)
  have hxt : Tendsto x atTop atTop :=
    tendsto_atTop_mono (fun j => le_trans (le_add_of_nonneg_right zero_le_one) (hx j))
      tendsto_natCast_atTop_atTop
  obtain ⟨k, z, a, b, hk, hz, ha, hb, hba⟩ := h x hx0 hxt
  have hle : 1 * a ≤ b := by
    refine le_of_tendsto_of_tendsto' ((ht.comp hk).mul ha) hb fun j => ?_
    rw [Function.comp_apply, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hcontra _).le (hz _)
  exact hba.not_ge (by simpa only [one_mul] using hle)

end UniqueCFT.Dyadic
end
