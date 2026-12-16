module

public import UniqueCFT.Entropy.Isolated.LatticeScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The deletion comparison at positive arm length. Subtracting the
linear rate before dropping the terminal excess retains the finite arm
price even when the slope at zero has no uniform bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Sweep Set Filter

variable {S : Finset Site → ℝ} {X B : Set ℂ} {R L m d e b N : ℝ} {n : ℕ}

/-- Keep the entire last arm on the left hand side. -/
theorem cap_erase_excess (hs : StripEntropy S b) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d)
    (he : 0 < e) (hr : e < R) (hsq : 2*R*e < m^2) (hX : Window X)
    (hx : X ⊆ slice L m d e) (hn : 0 < n) :
    (n:ℝ) * eraseCost S (capWindow (2*R) L) X + excess S R (n*L) ≤
      eraseCost S (band (2*R) 0 (n*L)) (series (fun i : ℕ => atX (i*L) X) n) +
        n * excess S R L := by
  have hi : X ⊆ capWindow (2*R) L := hx.trans ((slice_subset hd).trans (Pulse.shallow_inside hm hr))
  have h := deletion_bound (T := fun i => capWindow (2*R) (i*L)) hs.submod
    (fun i => window_atX (i*L) (window_cap R L)) (fun i => window_atX (i*L) hX)
    (fun _ _ hij => row_disjoint hL hm hd (he.trans hr) hsq hx hij)
    (fun _ hk => series_cap hL hk) (fun _ => atX_mono _ hi)
    (fun k _ => average_cap_inter hs.translate hL k) hn
  simp only [eraseCost_atX hs.translate _ (window_cap R L) hX,average_atX hs.translate _
    (window_cap R L),average_cap hs.translate,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
    Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn.ne'),Nat.cast_one] at h
  have hh := eraseCost_anti hs.submod (band_window (2*R) 0 (n*L)) (window_cap R (n*L))
    (window_series (fun i => window_atX (i*L) hX) n) (band_in_cap R (n*L))
    ((row_shallow hL hm hd hx n).trans (shallowBand_subset (by linarith : e < 2*R) _ _))
  unfold excess
  linarith only [h,hh]

theorem eraseCost_finite (hs : StripEntropy S b) (hb : BddAbove (stripRate S '' Ioi 0))
    (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (he : 0 < e) (hr : e < R)
    (hsq : 2*R*e < m^2) (hX : Window X) (hB : Window B) (hx : X ⊆ slice L m d e)
    (hu : B ⊆ above 0) (hi : X ⊆ B) (hp : Disjoint (prior d e) B) :
    eraseCost S (capWindow (2*R) L) X - eraseCost S B X ≤
      excess S R L + L * stripGap S (2*R-e) := by
  obtain ⟨D,H,hD,hH,hU⟩ := exists_row_box R hB hu
  obtain ⟨t,ht,hlim⟩ := eraseCost_strip_rate hs hb hL hD he.le (by linarith) hH
  rw [← sub_le_iff_le_add']
  refine le_trans (ge_of_tendsto hlim ?_) ht
  filter_upwards [eventually_gt_atTop 0] with n hn
  have h := deletion_upper hs.submod (fun i => window_atX (i*L) hB)
    (fun i => window_atX (i*L) hX) (band_window H (-D) (n*L+D)) (fun _ => atX_mono _ hi)
    n (fun _ hi => row_in_box hL hU hi) (fun _ _ hij => row_previous hL hx hp hij)
  simp only [eraseCost_atX hs.translate _ hB hX,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at h
  have hh := eraseCost_mono hs.submod (band_window (2*R) 0 (n*L)) (band_window H (-D) (n*L+D))
    (window_series (fun i => window_atX (i*L) hX) n) (shallowBand_window e 0 (n*L))
    (band_extend hD hH (n*L)) (row_shallow hL hm hd hx n)
    (shallowBand_subset (by linarith : e < 2*R) _ _)
  apply (le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr
  linarith only [h,hh,cap_erase_excess hs hL hm hd he hr hsq hX hx hn,
    excess_nonneg hs.submod hs.translate hs.nonneg R (show 0 ≤ n*L by positivity)]

theorem eraseCost_magnify_finite (hs : StripEntropy S b) (hb : BddAbove (stripRate S '' Ioi 0))
    (hN : 0 < N) (hL : 0 < L) (hm : 0 < m) (hd : m ≤ d) (he : 0 < e) (hr : e < R)
    (hsq : 2*R*e < m^2) (hX : Window X) (hB : Window B) (hx : X ⊆ slice L m d e)
    (hu : B ⊆ above 0) (hi : X ⊆ B) (hp : Disjoint (prior d e) B) :
    eraseCost S (magnify N (capWindow (2*R) L)) (magnify N X) -
      eraseCost S (magnify N B) (magnify N X) ≤
        excess S (N*R) (N*L) + (N*L) * stripGap S (2*(N*R)-N*e) := by
  rw [magnify_cap hN]
  refine eraseCost_finite hs hb (mul_pos hN hL) (mul_pos hN hm)
    (mul_le_mul_of_nonneg_left hd hN.le) (mul_pos hN he) (mul_lt_mul_of_pos_left hr hN)
    (magnify_margin hN hsq) (hX.magnify hN) (hB.magnify hN) ?_
    (magnify_above hN hu) (magnify_mono _ hi) ?_
  · rw [← magnify_slice hN]
    exact magnify_mono _ hx
  · rw [← magnify_prior hN]
    exact magnify_disjoint hN hp

end UniqueCFT.Entropy.Isolated
end
