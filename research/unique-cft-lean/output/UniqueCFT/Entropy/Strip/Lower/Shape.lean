module

public import UniqueCFT.Entropy.Strip.Lower.Identification

/-! Real-width regularity inherited by any pointwise strip reading.
This uses only the concavity and monotonicity of the lattice strip
entropy, independently of the geometric argument in null coordinates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set MeasureTheory Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b C d N w x y : ℝ} {i : ℝ → ℝ}

/-- At a positive scale the width deficit is convex. -/
theorem StripEntropy.convex_deficit (h : StripEntropy S b) (hN : 0 < N) :
    ConvexOn ℝ (Ioi 0) (fun w => N * stripGap S (N*w)) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv he
  have hc := (stripRate_concave h.submod h.translate h.nonneg h.site).2
    (mul_pos hN hx) (mul_pos hN hy) hu hv he
  simp only [smul_eq_mul] at hc ⊢
  rw [show u*(N*x)+v*(N*y) = N*(u*x+v*y) by ring] at hc
  unfold stripGap
  linarith only [mul_le_mul_of_nonneg_left hc hN.le,
    congrArg (· * (N * stripCeiling S)) he]

variable {a : ℕ → ℝ}

/-- Pointwise convergence on positive widths suffices for ordinary
convexity of the limiting rate. -/
theorem StripEntropy.convex_reading (h : StripEntropy S b)
    (ha : Tendsto a atTop atTop)
    (ht : ∀ w : ℝ, 0 < w → Tendsto (fun n => a n * stripGap S (a n*w)) atTop (𝓝 (i w))) :
    ConvexOn ℝ (Ioi 0) i := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv he
  have hw := convex_Ioi (0 : ℝ) hx hy hu hv he
  apply le_of_tendsto_of_tendsto (ht _ hw)
    (((ht x hx).const_smul u).add ((ht y hy).const_smul v))
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  exact (h.convex_deficit hn).2 hx hy hu hv he

theorem StripEntropy.antitone_reading (h : StripEntropy S b)
    (ha : Tendsto a atTop atTop)
    (ht : ∀ w : ℝ, 0 < w → Tendsto (fun n => a n * stripGap S (a n*w)) atTop (𝓝 (i w))) :
    AntitoneOn i (Ioi 0) := by
  intro x hx y hy hxy
  apply le_of_tendsto_of_tendsto (ht y hy) (ht x hx)
  filter_upwards [ha.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (h.monotone (mul_pos hn hx) (mul_pos hn hy) (mul_le_mul_of_nonneg_left hxy hn.le)) _) hn.le

/-- A locally uniform width modulus, with constants from the original
lattice estimate and no dependence on the limiting law. -/
theorem StripEntropy.reading_stability (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d)
    (ha : Tendsto a atTop atTop)
    (ht : ∀ w : ℝ, 0 < w → Tendsto (fun n => a n * stripGap S (a n*w)) atTop (𝓝 (i w)))
    (hw : 0 < w) (hx : w ≤ x) (hy : w ≤ y) :
    |i x - i y| ≤ (4*C/w^2) * |x-y| := by
  apply le_of_tendsto (((ht x (hw.trans_le hx)).sub (ht y (hw.trans_le hy))).abs)
  filter_upwards [ha.eventually (eventually_gt_atTop 0),
    (ha.atTop_mul_const (half_pos hw)).eventually (eventually_ge_atTop d)] with n hn hd
  exact h.width_stability he hp hn hw hd hx hy

end UniqueCFT.Entropy.Sweep
end
