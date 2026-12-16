module

public import UniqueCFT.Entropy.Strip.Lower.Filling

/-! Recover a profitable finite block from the limiting width reading
itself. The block is placed at a slightly wider lattice spacing so it
can be transferred back to the given continuum separation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d w ζ : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {N : ℕ → ℝ}

private theorem unscale_partition {a u m θ B x η : ℝ} (ha : 0 < a) (hm : 0 < m)
    (hu : 0 < u) (ht : 0 < θ) (hx : η < a * x)
    (hp : x ≤ B / (m^2*(a*u)) + 50*C/(m*θ*(a*u))) :
    (η - 50*C/(m*θ*u)) * (m^2*u) < B := by
  have hh := hx.trans_le (mul_le_mul_of_nonneg_left hp ha.le)
  rw [show a * (B / (m^2*(a*u)) + 50*C/(m*θ*(a*u))) =
    B/(m^2*u) + 50*C/(m*θ*u) by field_simp] at hh
  exact (lt_div_iff₀ (by positivity : 0 < m^2*u)).mp (sub_lt_iff_lt_add.mpr hh)

theorem StripEntropy.exists_recovery_block (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hw : 0 < w)
    (hu : FixedRectangles S J N) (hζ : ζ < canonicalRate J w) :
    ∃ δ D W g : ℝ, 0 < δ ∧ 0 < D ∧ 0 < W ∧ 0 < g ∧
      ∀ᶠ n in atTop, ζ * (W+g) + 2*C*(3+max D W/g) <
        stripMI S (N n*D) (N n*W) (N n*(w+2*δ)) := by
  obtain ⟨η, hη, hη'⟩ := exists_between hζ
  obtain ⟨v, hv, hv'⟩ := exists_between hη'
  obtain ⟨δ, hδ, hd, hδ', _⟩ := small_offset hw (sub_pos.mpr hv) (4*C/(w/2)^2)
  let u := w+4*δ
  have hu' : 0 < u := by unfold u; positivity
  let θ := δ/u
  have ht : 0 < θ := div_pos hδ hu'
  have ht' : 8*θ ≤ 1 := by
    rw [show θ = δ/u by rfl, ← mul_div_assoc, div_le_iff₀ hu', one_mul]
    unfold u
    linarith
  have hz : (1-2*θ)*u = w+2*δ := by
    rw [sub_mul, one_mul, mul_assoc, show θ = δ/u by rfl, div_mul_cancel₀ _ hu'.ne']
    unfold u
    ring
  obtain ⟨m, h₈, hb⟩ := exists_repeat_budget hu' ht hη C
  have hm' : 0 < m := by linarith only [h₈]
  let D := (m+2*θ)*u
  let W := (m^2+m+2*θ)*u
  have hDW : D ≤ W := mul_le_mul_of_nonneg_right
    (by linarith only [sq_nonneg m]) hu'.le
  refine ⟨δ, D, W, m, hδ, by dsimp only [D]; positivity,
    by dsimp only [W]; positivity, hm', ?_⟩
  have hrate := h.tendsto_canonicalRate he hp hc hm hC hN tendsto_const_nhds hw hu
  filter_upwards [hrate.eventually_const_lt hv', hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const (half_pos (half_pos hw))).eventually (eventually_ge_atTop d),
    ((hN.atTop_mul_const hu').const_mul_atTop ht).eventually (eventually_ge_atTop d)]
    with n hvn hn hdn htn
  have hst := h.width_stability he hp hn (half_pos hw) hdn
    (half_le_self hw.le) (show w/2 ≤ u by unfold u; linarith)
  rw [show w-u = -(4*δ) by unfold u; ring, abs_neg, abs_of_pos (by positivity : 0 < 4*δ)] at hst
  have heta : η < N n * stripGap S (N n*u) := by
    linarith only [hvn, (abs_le.mp hst).2, hδ']
  have hp' := h.gap_upper he hp hc hC (mul_pos hn hu') h₈ ht ht' htn
  rw [mul_left_comm (m+2*θ), mul_left_comm (m^2+m+2*θ), mul_left_comm (1-2*θ), hz] at hp'
  rw [max_eq_right hDW]
  exact hb.trans (unscale_partition hn hm' hu' ht heta hp')

end UniqueCFT.Entropy.Sweep
end
