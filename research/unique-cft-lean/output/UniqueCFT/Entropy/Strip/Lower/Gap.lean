module

public import UniqueCFT.Entropy.Strip.Lower.Join

/-! The finite block lower bound and its infinite-length consequence.
The depth of the enclosing strip tends to infinity only after the
length limit at fixed depth. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d D W w g : ℝ}

/-- A row of `n` blocks, separated by gaps, fits into a strip of
length `n * (W + g)`. The same estimate includes `n = 0`. -/
theorem StripEntropy.blocks_lower (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 ≤ w)
    (hW : 0 < W) (hg : 0 < g) (hd : d ≤ g) (n : ℕ) :
    (n : ℝ) * (stripMI S D W w - 2 * C * (3 + max D W / g)) ≤
      stripMI S D (n * (W+g)) w := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_mul]
    exact h.stripMI_nonneg _ _ _
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, add_mul, one_mul, one_mul]
    exact (add_le_add_left ih _).trans (h.join_lower he hp hD hw hW hg hd (by positivity))

/-- Passage from a block bound to the per-length rate at any greater
depth. The end-cap error vanishes in the length limit. -/
theorem StripEntropy.lower_at_depth (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 < w)
    (hW : 0 < W) (hg : 0 < g) (hd : d ≤ g) {K : ℝ} (hK : D ≤ K) (hk : d ≤ K) :
    (stripMI S D W w - 2 * C * (3 + max D W / g)) / (W + g) ≤ depthRate S K w + C / K := by
  have hK' := hD.trans_le hK
  have ht := (h.tendsto_base hK'.le hw.le).add (tendsto_affine_div (C/K) (C + 4*K*w*b))
  have hlen : Tendsto (fun n : ℕ => (n : ℝ) * (W+g)) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_mul_const (add_pos hW hg)
  apply ge_of_tendsto (ht.comp hlen)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    hlen.eventually (hp.eventually_le h.site hK' hk hw)] with n hn hn'
  let L := (n : ℝ) * (W+g)
  have hL : 0 < L := by unfold L; positivity
  have hu : stripMI S K L w ≤ stripBase S K L w + (C / K * L + (C + 4 * K * w * b)) := by
    rw [stripMI_decomposition h.translate h.site hK'.le hw.le hL.le]
    refine add_le_add_right (hn'.trans_eq ?_) _
    change C * (1 + L/K) + 4 * K * w * b = _
    field_simp
    ring
  have hm := h.stripMI_mono hK (le_refl L) hw.le
  have hh := ((h.blocks_lower he hp hD hw.le hW hg hd n).trans hm).trans hu
  change _ ≤ stripBase S K L w / L + (C/K * L + (C + 4*K*w*b)) / L
  rw [← add_div]
  refine le_trans ?_ (div_le_div_of_nonneg_right hh hL.le)
  exact (mul_div_mul_left _ _ (by positivity : (n : ℝ) ≠ 0)).symm.le

/-- The gap lower bound for any single bounded rectangle pair. It does
not assume existence of an infinite-depth mutual information. -/
theorem StripEntropy.stripGap_lower (h : StripEntropy S b) (he : ExteriorMonotone S)
    (hp : BufferedExterior S C d) (hD : 0 < D) (hw : 0 < w)
    (hW : 0 < W) (hg : 0 < g) (hd : d ≤ g) :
    (stripMI S D W w - 2 * C * (3 + max D W / g)) / (W + g) ≤ stripGap S w := by
  have ht := (h.tendsto_depthRate hp w).add
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun K : ℝ => C / K) atTop (𝓝 0))
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop D, eventually_ge_atTop d] with K hK hk
  exact h.lower_at_depth he hp hD hw hW hg hd hK hk

end UniqueCFT.Entropy.Sweep
end
