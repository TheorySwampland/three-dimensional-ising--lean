module

public import UniqueCFT.Entropy.Strip.Lower.Approximation

/-! The lower limit along any real mesh sequence. Only one bounded
positive-distance window is transferred after fixing a strict target.
In particular there is no interchange of a mesh limit and a strip limit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d w ζ : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {N r : ℕ → ℝ}

/-- The physical input for the lower bound. The limiting window is
strictly inside the sampled windows on all four sides. No upper estimate
on the sampled windows is part of this hypothesis. -/
def RectangleLower (S : Finset Site → ℝ) (J : ℝ → ℝ → ℝ → ℝ) (N r : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ D W ε : ℝ, 0 < D → 0 < W → 0 < ε → ∀ y : ℝ, y < J D W (w + 2*ε) →
    ∀ᶠ n in atTop, y < stripMI S (N n * (D + 2*ε)) (N n * (W + 2*ε)) (N n * r n)

/-- Scaling a bounded window and its auxiliary gap by the same real
mesh factor leaves the two end costs unchanged. -/
theorem StripEntropy.scaled_lower (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) {a D W g : ℝ} (ha : 0 < a)
    (hD : 0 < D) (hW : 0 < W) (hg : 0 < g) (hd : d ≤ a*g) (hw : 0 < w) :
    stripMI S (a*D) (a*W) (a*w) ≤
      a * stripGap S (a*w) * (W+g) + 2*C*(3 + max D W / g) := by
  have hh := (div_le_iff₀ (by positivity : 0 < a*W + a*g)).mp
    (h.stripGap_lower he hp (mul_pos ha hD) (mul_pos ha hw) (mul_pos ha hW) (mul_pos ha hg) hd)
  have hm : max (a * D) (a * W) = a * max D W := by
    rcases le_total D W with hl | hl
    · rw [max_eq_right hl, max_eq_right (mul_le_mul_of_nonneg_left hl ha.le)]
    · rw [max_eq_left hl, max_eq_left (mul_le_mul_of_nonneg_left hl ha.le)]
  rw [hm, mul_div_mul_left _ _ ha.ne', ← mul_add, mul_left_comm (stripGap S _), ← mul_assoc] at hh
  exact sub_le_iff_le_add.mp hh

private theorem choose_margin (hi : ContinuousAt i w) (hζ : ζ < i w) :
    ∃ ε : ℝ, 0 < ε ∧ ζ < i (w + 2*ε) := by
  have ht : Tendsto (fun ε : ℝ => w + 2*ε) (𝓝[>] 0) (𝓝 w) := by
    simpa only [mul_zero, add_zero, id_eq] using ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Ioi (0 : ℝ)) (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))).const_mul (2 : ℝ)).const_add w
  have hv : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  exact (hv.and ((hi.tendsto.comp ht).eventually_const_lt hζ)).exists

/-- A fixed interior margin needs no continuity of the continuum rate.
The width shift can be handled solely by lattice concavity. -/
theorem StripEntropy.lower_of_rectangle (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w))
    (hw : 0 < w) (hj : RectangleApproximation J i)
    (hl : RectangleLower S J N r w) {ε : ℝ} (hε : 0 < ε) (hζ : ζ < i (w+2*ε)) :
    ∀ᶠ n in atTop, ζ < N n * stripGap S (N n * r n) := by
  obtain ⟨D, W, g, hD, hW, hg, hgood⟩ :=
    hj.good_block (by positivity : 0 < w + 2*ε) hζ C ε
  filter_upwards [hl D W ε hD hW hε _ hgood, hN.eventually (eventually_gt_atTop 0),
    (hN.atTop_mul_const hg).eventually (eventually_ge_atTop d),
    hr.eventually_const_lt hw] with n hJ hn hd hpos
  have hu := h.scaled_lower he hp hn (by positivity : 0 < D + 2*ε)
    (by positivity : 0 < W + 2*ε) hg hd hpos
  have hmul := (add_lt_add_iff_right _).mp (hJ.trans_le hu)
  exact lt_of_mul_lt_mul_right hmul (by positivity)

/-- Every lower target is attained on all sufficiently fine grids.
The real multipliers need not be integral or monotone. -/
theorem StripEntropy.eventually_stripGap_lower (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w))
    (hw : 0 < w) (hi : ContinuousAt i w) (hj : RectangleApproximation J i)
    (hl : RectangleLower S J N r w) (hζ : ζ < i w) :
    ∀ᶠ n in atTop, ζ < N n * stripGap S (N n * r n) := by
  obtain ⟨ε, hε, ht⟩ := choose_margin hi hζ
  exact h.lower_of_rectangle he hp hN hr hw hj hl hε ht

end UniqueCFT.Entropy.Sweep
end
