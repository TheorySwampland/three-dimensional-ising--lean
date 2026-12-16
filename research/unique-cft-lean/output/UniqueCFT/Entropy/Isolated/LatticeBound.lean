module

public import UniqueCFT.Entropy.Isolated.LatticeCap
public import UniqueCFT.Entropy.Isolated.LatticeRow
public import UniqueCFT.Entropy.Isolated.StripRate
public import UniqueCFT.Entropy.SweepResult
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-period deletion bound on the lattice

Merge the marked caps before deleting their marks. For the upper
comparison delete the marks from one large rectangle, in order.
Enlarging their union to a complete shallow strip leaves four ordinary
strip costs. The extra length at either endpoint is fixed while the
number of periods tends to infinity.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set Filter

variable {S : Finset Site → ℝ} {X B : Set ℂ} {R L m d e D H b : ℝ} {n : ℕ}

private theorem cap_excess (hs : StripEntropy S b) (hr : 0 < R) (hL : 0 < L)
    (hn : 0 < n) :
    (n:ℝ) * cost S R L - cost S R (n*L) - ((n-1:ℕ):ℝ)*diskCost S R ≤
      n*(L*contactRate S R) := by
  have hh := hs.straightSweep hr
  have hl := mul_le_mul_of_nonneg_left (hh.excess_bounds L hL.le).2 (Nat.cast_nonneg n)
  have hu := (hh.excess_bounds (n*L) (by positivity)).1
  rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'),Nat.cast_one]
  unfold excess at hl hu
  linarith only [hl,hu]

theorem cap_erase (hs : StripEntropy S b) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d)
    (he : 0 < e) (hr : e < R) (hsq : 2*R*e < m^2) (hX : Window X)
    (hx : X ⊆ slice L m d e) (hn : 0 < n) :
    (n:ℝ) * eraseCost S (capWindow (2*R) L) X ≤
      eraseCost S (band (2*R) 0 (n*L)) (series (fun i : ℕ => atX (i*L) X) n) +
        n*(L*contactRate S R) := by
  have hi : X ⊆ capWindow (2*R) L := hx.trans ((slice_subset hd).trans (Pulse.shallow_inside hm hr))
  have h := deletion_bound (T := fun i => capWindow (2*R) (i*L)) hs.submod
    (fun i => window_atX (i*L) (window_cap R L)) (fun i => window_atX (i*L) hX)
    (fun _ _ hij => row_disjoint hL hm hd (he.trans hr) hsq hx hij)
    (fun _ hk => series_cap hL hk) (fun _ => atX_mono _ hi)
    (fun k _ => average_cap_inter hs.translate hL k) hn
  simp only [eraseCost_atX hs.translate _ (window_cap R L) hX,average_atX hs.translate _
    (window_cap R L),average_cap hs.translate,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hh := eraseCost_anti hs.submod (band_window (2*R) 0 (n*L)) (window_cap R (n*L))
    (window_series (fun i => window_atX (i*L) hX) n) (band_in_cap R (n*L))
    ((row_shallow hL hm hd hx n).trans (shallowBand_subset (by linarith : e < 2*R) _ _))
  linarith only [h,hh,cap_excess hs (he.trans hr) hL hn]

theorem eraseCost_row (hs : StripEntropy S b) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d)
    (he : 0 < e) (hr : e < R) (hsq : 2*R*e < m^2) (hX : Window X) (hB : Window B)
    (hx : X ⊆ slice L m d e) (hi : X ⊆ B) (hp : Disjoint (prior d e) B)
    (hD : 0 ≤ D) (hH : 2*R ≤ H) (hu : B ⊆ band H (-D) D) (hn : 0 < n) :
    eraseCost S (capWindow (2*R) L) X - eraseCost S B X - L*contactRate S R ≤
      (eraseCost S (band (2*R) 0 (n*L)) (shallowBand e 0 (n*L)) -
        eraseCost S (band H (-D) (n*L+D)) (shallowBand e 0 (n*L))) / n := by
  have h := deletion_upper hs.submod (fun i => window_atX (i*L) hB)
    (fun i => window_atX (i*L) hX) (band_window H (-D) (n*L+D)) (fun _ => atX_mono _ hi)
    n (fun _ hi => row_in_box hL hu hi) (fun _ _ hij => row_previous hL hx hp hij)
  simp only [eraseCost_atX hs.translate _ hB hX,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hh := eraseCost_mono hs.submod (band_window (2*R) 0 (n*L)) (band_window H (-D) (n*L+D))
    (window_series (fun i => window_atX (i*L) hX) n) (shallowBand_window e 0 (n*L))
    (band_extend hD hH (n*L)) (row_shallow hL hm hd hx n)
    (shallowBand_subset (by linarith : e < 2*R) _ _)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr
  linarith only [h,hh,cap_erase hs hL hm hd he hr hsq hX hx hn]

/-- The upper window can be any bounded part of the upper half-plane
that contains the mark and misses the previous shallow half-strip. -/
theorem eraseCost_bound (hs : StripEntropy S b) (hb : BddAbove (stripRate S '' Ioi 0))
    (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (he : 0 < e) (hr : e < R)
    (hsq : 2*R*e < m^2) (hX : Window X) (hB : Window B) (hx : X ⊆ slice L m d e)
    (hu : B ⊆ above 0) (hi : X ⊆ B) (hp : Disjoint (prior d e) B) :
    eraseCost S (capWindow (2*R) L) X - eraseCost S B X ≤
      L*(contactRate S R + stripGap S (2*R-e)) := by
  obtain ⟨D,H,hD,hH,hU⟩ := exists_row_box R hB hu
  obtain ⟨t,ht,hlim⟩ := eraseCost_strip_rate hs hb hL hD he.le (by linarith) hH
  have hh := ge_of_tendsto hlim ((eventually_gt_atTop 0).mono fun _ hn =>
    eraseCost_row hs hL hm hd he hr hsq hX hB hx hi hp hD hH hU hn)
  linarith only [ht,hh]

end UniqueCFT.Entropy.Isolated
end
