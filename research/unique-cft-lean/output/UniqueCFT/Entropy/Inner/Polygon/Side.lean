module

public import UniqueCFT.Entropy.Inner.Polygon.Partial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Simultaneously increasing all n segment lengths. Concavity compares
each short extension with a fixed positive extension. Sending the side
increment to zero first gives the lower derivative needed under a label
average, without assuming differentiability in all lengths at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {M l d : ℝ} {n : ℕ}

theorem elongated_nondecreasing (h : StripEntropy S M) {A : Set ℂ}
    (ha : Window A) (ho : IsOpen A) (hc : Convex ℝ A)
    {t : ℝ} (ht : 0 ≤ t) : elongated S A 0 ≤ elongated S A t := by
  rcases ht.eq_or_lt with rfl | ht'
  · exact le_rfl
  have hh := elongated_concave h ha ho hc
  have hp : ∀ u, 0 ≤ u → 0 ≤ elongated S A u := fun _ _ => average_nonneg h.nonneg _
  have hu := le_slope_of_tendsto hh (tendsto_rate hh hp) le_rfl ht'
  rw [slope_def_field, sub_zero, le_div_iff₀ ht'] at hu
  exact sub_nonneg.mp ((mul_nonneg (rate_nonneg hp) ht).trans hu)

theorem average_side_mono (h : StripEntropy S M) (n : ℕ) (r : ℝ) :
    MonotoneOn (fun x => average S (rounded n x r)) (Ici 0) := by
  intro x hx y _ hxy
  change average S (rounded n x r) ≤ average S (rounded n y r)
  apply sub_nonneg.mp
  rw [← add_sub_cancel x y, average_side_sum h.translate n hx (sub_nonneg.mpr hxy)]
  exact Finset.sum_nonneg fun _ _ => sub_nonneg.mpr
    (elongated_nondecreasing h (window_partial _ _ _ _ _) (open_body _ _)
      (convex_body _ _) (sub_nonneg.mpr hxy))

theorem partial_secant (h : StripEntropy S M) (hl : 0 < l) (n k : ℕ) (r : ℝ)
    (hd : d < initialSlope S (rounded n l r)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), d < slope (elongated S (partialBody n k l u r)) 0 u := by
  obtain ⟨_,⟨t,ht,rfl⟩,hd'⟩ := exists_lt_of_lt_csSup
    (nonempty_Ioi.image (slope (elongated S (rounded n l r)) 0)) hd
  have ht' : 0 < t := ht
  have he : Tendsto (fun u => slope (elongated S (partialBody n k l u r)) 0 t)
      (𝓝[>] (0:ℝ)) (𝓝 (slope (elongated S (rounded n l r)) 0 t)) := by
    simp only [slope_def_field, sub_zero]
    exact ((tendsto_partial h.site hl n k r t).sub
      (tendsto_partial h.site hl n k r 0)).div_const _
  filter_upwards [he.eventually_const_lt hd', Ioc_mem_nhdsGT ht'] with u hu htu
  have hc := elongated_concave h (window_partial n k l u r) (open_body _ _) (convex_body _ _)
  exact hu.trans_le (hc.antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 from le_rfl)
    ⟨htu.1.le,htu.1⟩ ⟨ht'.le,ht'⟩ htu.2)

/-- Each of the n directions contributes at least the same limiting
horizontal derivative to the lower right quotient. -/
theorem side_quotient (h : StripEntropy S M) (hl : 0 < l) (n : ℕ) (r : ℝ)
    (hd : d < initialSlope S (rounded n l r)) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), (n:ℝ) * d ≤
      (average S (rounded n (l+u) r) - average S (rounded n l r)) / u := by
  have he : ∀ᶠ u in 𝓝[>] (0:ℝ), ∀ k ∈ Finset.range n,
      d < slope (elongated S (partialBody n k l u r)) 0 u :=
    (eventually_all_finset _).mpr fun k _ => partial_secant h hl n k r hd
  filter_upwards [he,self_mem_nhdsWithin] with u hu (hp : 0 < u)
  have hc : (n:ℝ) * d * u = ∑ _ ∈ Finset.range n, d*u := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_assoc]
  rw [average_side_sum h.translate n hl.le hp.le, le_div_iff₀ hp, hc]
  refine Finset.sum_le_sum fun k hk => ?_
  have ht := hu k hk
  rw [slope_def_field, sub_zero, lt_div_iff₀ hp] at ht
  exact ht.le

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
