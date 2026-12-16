module

public import UniqueCFT.Entropy.Inner.Polygon.Limit
public import UniqueCFT.Entropy.Inner.Polygon.Fiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The original rounded polygon has a finite right derivative when
extended along a side. Its difference from the full-width strip rate
pays for the selected leading arc, with the exact radius factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

/-- Right derivative at zero of the horizontally extended entropy,
expressed as the supremum of its forward secants. -/
def initialSlope (S : Finset Site → ℝ) (A : Set ℂ) :=
  sSup (slope (elongated S A) 0 '' Ioi 0)

/-- Perimeter-subtracted horizontal derivative of a rounded polygon. -/
def sideDerivative (S : Finset Site → ℝ) (n : ℕ) (q r : ℝ) :=
  initialSlope S (rounded n (side n q r) r) - stripCeiling S

variable {S : Finset Site → ℝ} {M r η q s : ℝ} {n : ℕ}

theorem rounded_slope_bound (h : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q)
    (hs : 0 < s) :
    slope (elongated S (rounded n (side n q r) r)) 0 s ≤ 2*q*M := by
  have hw : Complex.im '' rounded n (side n q r) r = Ioo (r-q-q) (r-q+q) := by
    rw [projected_width hn hr hq, sub_add_cancel, show r-q-q = r-2*q by ring]
  have he := elongated_bound h (window_rounded _ _ _) (open_rounded _ _ _)
    (convex_rounded _ _ _) hw (hr.le.trans hq) hs.le
  rw [slope_def_field,sub_zero,div_le_iff₀ hs,mul_comm _ s]
  exact (le_abs_self _).trans he

theorem rounded_slope_le (h : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q)
    (hs : 0 < s) :
    let A := rounded n (side n q r) r
    slope (elongated S A) 0 s ≤ initialSlope S A := by
  refine le_csSup ⟨2*q*M, ?_⟩ (mem_image_of_mem _ hs)
  rintro _ ⟨u,hu,rfl⟩
  exact rounded_slope_bound h hn hr hq hu

theorem rounded_deriv (h : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q) :
    let A := rounded n (side n q r) r
    HasDerivWithinAt (elongated S A) (initialSlope S A) (Ici 0) 0 := by
  let A := rounded n (side n q r) r
  have hc := elongated_concave h (window_rounded n (side n q r) r)
    (open_rounded _ _ _) (convex_rounded _ _ _)
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply tendsto_order.mpr
  constructor
  · intro x hx
    obtain ⟨_,⟨u,hu,rfl⟩,he⟩ := exists_lt_of_lt_csSup
      (nonempty_Ioi.image (slope (elongated S A) 0)) hx
    filter_upwards [Ioc_mem_nhdsGT (show 0 < u from hu)] with y hy
    exact he.trans_le ((hc.antitoneOn_slope_gt (show (0:ℝ) ∈ Ici 0 from le_rfl))
      ⟨hy.1.le,hy.1⟩ ⟨le_of_lt hu,hu⟩ hy.2)
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact (rounded_slope_le h hn hr hq hy).trans_lt hx

theorem sideDerivative_deriv (h : StripEntropy S M) (hn : 2 ≤ n) (hr : 0 < r) (hq : r ≤ q) :
    HasDerivWithinAt (fun u => elongated S (rounded n (side n q r) r) u - u * stripCeiling S)
      (sideDerivative S n q r) (Ici 0) 0 := by
  have he : HasDerivWithinAt (fun u : ℝ => u * stripCeiling S) (stripCeiling S) (Ici 0) 0 :=
    by simpa using (hasDerivWithinAt_id (s := Ici 0) (x := (0:ℝ))).mul_const (stripCeiling S)
  exact (rounded_deriv h hn hr hq).sub he

theorem edgeCost_nonneg (h : StripEntropy S M) {A : Set ℂ} (ho : IsOpen A)
    (r : ℝ) (hη : η ≤ π) : 0 ≤ edgeCost S r A η := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
  exact edgeDensity_nonneg h ho ⟨hθ.1,hθ.2.trans_le hη⟩ r

/-- The selected common arc is controlled by the excess initial
slope over the asymptotic strip rate. -/
theorem edgeCost_le_sideDerivative (h : StripEntropy S M) (hn : 2 ≤ n)
    (hr : 0 < r) (hq : r ≤ q) (hη : η ∈ Icc 0 (turn n)) :
    edgeCost S r (rounded n (side n q r) r) η ≤
      r * (sideDerivative S n q r + stripGap S (2*q)) := by
  rw [sideDerivative, stripGap, sub_add_sub_cancel]
  exact edgeCost_le h hn hr hq hη (fun _ hs => rounded_slope_le h hn hr hq hs)

theorem sideDerivative_add_gap_nonneg (h : StripEntropy S M) (hn : 2 ≤ n)
    (hr : 0 < r) (hq : r ≤ q) : 0 ≤ sideDerivative S n q r + stripGap S (2*q) := by
  have hη := (turn_half hn).2.trans (half_le_self pi_pos.le)
  have he := edgeCost_le_sideDerivative h hn hr hq (show turn n ∈ Icc 0 (turn n)
    from ⟨(turn_half hn).1.le,le_rfl⟩)
  exact nonneg_of_mul_nonneg_right
    ((edgeCost_nonneg h (open_rounded _ _ _) r hη).trans he) hr

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
