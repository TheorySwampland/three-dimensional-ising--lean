module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Algebra.BigOperators.Field

/-! A bound outside each fixed box controls the zero Fourier mode on growing tori. -/

@[expose] public section

namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open scoped BigOperators Topology

/-- A bounded exceptional set contributes at most its cardinality to the
unnormalized zero mode. The bound outside the set may depend on the box. -/
theorem sum_le_nearCard_add_far {T : Type*} [Fintype T] (B : Finset T)
    (G : T → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hnear : ∀ z ∈ B, G z ≤ 1) (hfar : ∀ z ∉ B, G z ≤ δ) :
    ∑ z, G z ≤ (B.card : ℝ) + Fintype.card T * δ := by
  classical
  calc
    ∑ z, G z ≤ ∑ z, ((if z ∈ B then (1 : ℝ) else 0) + δ) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z ∈ B
      · simpa [hz] using (hnear z hz).trans (le_add_of_nonneg_right hδ)
      · simpa [hz] using hfar z hz
    _ = _ := by simp [Finset.sum_add_distrib]

/-- Suppose the far two-point function is bounded by a box magnetization
tending to zero. The normalized zero mode becomes arbitrarily small as the
torus grows, since a fixed box occupies a vanishing fraction of its sites. -/
theorem eventually_torusAverage_lt_of_farBound
    {T : ℕ → Type*} [∀ k, Fintype (T k)]
    (G : ∀ k, T k → ℝ) (B : (r k : ℕ) → Finset (T k))
    (b : ℕ → ℕ) (m : ℕ → ℝ)
    (hvol : Tendsto (fun k => Fintype.card (T k)) atTop atTop)
    (hcard : ∀ r k, (B r k).card ≤ b r)
    (hnear : ∀ k z, G k z ≤ 1)
    (hfar : ∀ r, ∀ᶠ k in atTop, ∀ z ∉ B r k, G k z ≤ m r)
    (hm : Tendsto m atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, (∑ z, G k z) / Fintype.card (T k) < ε := by
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨r, hr⟩ := (hm.eventually_lt_const hhalf).exists
  have hvol' : Tendsto (fun k => (Fintype.card (T k) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hvol
  filter_upwards [hfar r, hvol'.eventually_gt_atTop ((b r : ℝ) / (ε / 2))] with k hfar' hk
  have hcard' : (0 : ℝ) < Fintype.card (T k) :=
    (div_nonneg (Nat.cast_nonneg _) hhalf.le).trans_lt hk
  have hb : (b r : ℝ) < Fintype.card (T k) * (ε / 2) := (div_lt_iff₀ hhalf).mp hk
  have hB : ((B r k).card : ℝ) ≤ (b r : ℝ) := by exact_mod_cast hcard r k
  have hsum := sum_le_nearCard_add_far (B r k) (G k) hhalf.le
    (fun z _ => hnear k z) (fun z hz => (hfar' z hz).trans hr.le)
  apply (div_lt_iff₀ hcard').mpr
  linarith

end ConstructiveQFT.Model.Ising3D.ScalingLimit
