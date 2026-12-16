module

public import UniqueCFT.Selection.Potential
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A large fall in a table with a one-sided loss bound gives quiet
observations at every intermediate level. Only the choice of the initial
drop is common to the levels. The later subsequences may depend on the
level, and the initial height need not be bounded across tables. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

section Discrete

variable {M : ℕ → ℝ} {a b T L : ℕ} {e r : ℝ}

/-- Just before the first downward crossing, the entire preceding window
stays close to the target. The center has room for a later shift by one. -/
theorem LowerSlope.quiet_crossing (h : LowerSlope M T e) (he : 0 ≤ e)
    (ha : T ≤ a) (hab : a ≤ b) (hL : 0 < L)
    (hla : r + 4 * (L : ℝ) * e < M a) (hlb : M b ≤ r) :
    ∃ p, a + 2 * L ≤ p ∧ p + 2 * L ≤ b ∧
      Quiet M p (2 * L) (6 * (L : ℝ) * e) ∧ r ≤ M p ∧ M p ≤ r + 4 * (L : ℝ) * e := by
  classical
  have hcross : ∃ w, a ≤ w ∧ M w ≤ r := ⟨b, hab, hlb⟩
  let w := Nat.find hcross
  obtain ⟨haw, hw⟩ : a ≤ w ∧ M w ≤ r := Nat.find_spec hcross
  have hwb : w ≤ b := Nat.find_min' hcross ⟨hab, hlb⟩
  have hprev (n : ℕ) (hn : a ≤ n) (hnw : n < w) : r < M n :=
    lt_of_not_ge fun hle => Nat.find_min hcross hnw ⟨hn, hle⟩
  have hlong : a + 4 * L < w := by
    by_contra! hshort
    have hle := h.bound he ha haw hshort
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith only [hle, hla, hw]
  have hhigh (n : ℕ) (hn : w ≤ n + 4 * L) (hnw : n ≤ w) :
      M n ≤ r + 4 * (L : ℝ) * e := by
    have hle := h.bound he (a := n) (by omega) hnw hn
    norm_num only [Nat.cast_mul, Nat.cast_ofNat] at hle
    linarith only [hle, hw]
  have hlow (n : ℕ) (hn : a ≤ n) (hnw : n ≤ w) : r ≤ M n + e := by
    rcases hnw.eq_or_lt with rfl | hnw
    · have hle := h (w - 1) (by omega)
      rw [Nat.sub_add_cancel (by omega)] at hle
      exact (hprev (w - 1) (by omega) (by omega)).le.trans hle
    · exact (hprev n hn hnw).le.trans (le_add_of_nonneg_right he)
  let p := w - 2 * L
  have hp := (hprev p (by omega) (by omega)).le
  have hp' := hhigh p (by omega) (by omega)
  refine ⟨p, by omega, by omega, ?_, hp, hp'⟩
  intro n hn hn'
  have hle := hhigh n (by omega) (by omega)
  have hge := hlow n (by omega) (by omega)
  have he' : e ≤ (L : ℝ) * e := le_mul_of_one_le_left he (by exact_mod_cast hL)
  exact abs_le.mpr ⟨by linarith only [hge, hp', he', he], by linarith only [hle, hp, he', he]⟩

end Discrete

variable {M : ℕ → ℝ → ℝ} {T L a b : ℕ → ℕ} {e : ℕ → ℝ} {d s : ℝ}

/-- Every drop of fixed size contains quiet real observations at each
prescribed depth. A vanishing adjustment at depth zero ensures that
the first downward crossing occurs after a full window. -/
theorem PotentialControl.at_depth (h : PotentialControl M T L e)
    (hd : 0 < d) (ha : Tendsto a atTop atTop)
    (hdrop : ∀ᶠ k in atTop, T k ≤ a k ∧ a k ≤ b k ∧ d ≤ M k (a k) - M k (b k))
    (hs : s ∈ Icc 0 d) :
    ∃ t, QuietSequence M T L id t ∧
      Tendsto (fun k => M k (a k) - M k (t k)) atTop (𝓝 s) := by
  let u := fun k => max s (5 * (L k : ℝ) * e k)
  have hzero (c : ℝ) : Tendsto (fun k => c * (L k : ℝ) * e k) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using h.small.const_mul c
  have hu : Tendsto u atTop (𝓝 s) := by
    simpa only [u, max_eq_left hs.1] using (tendsto_const_nhds (x := s)).max (hzero 5)
  have hsel : ∀ᶠ k in atTop, ∃ p, a k + 2 * L k ≤ p ∧ p + 2 * L k ≤ b k ∧
      Quiet (sample (M k)) p (2 * L k) (6 * (L k : ℝ) * e k) ∧
      M k (a k) - u k ≤ M k p ∧ M k p ≤ M k (a k) - u k + 4 * (L k : ℝ) * e k := by
    filter_upwards [h.slope, h.nonneg, h.pos, hdrop, (hzero 5).eventually (gt_mem_nhds hd)]
      with k hsl he hl hw hsmall
    have hepos : 0 < e k := by
      by_contra! hle
      have hbound := hsl.sample_lower.accumulate hw.1 hw.2.1
      rw [le_antisymm hle he, mul_zero, add_zero] at hbound
      simp only [sample] at hbound
      linarith only [hbound, hw.2.2, hd]
    have hu' : u k ≤ d := max_le hs.2 hsmall.le
    have hpos := mul_pos (Nat.cast_pos.mpr hl : (0 : ℝ) < L k) hepos
    have hlu : 5 * (L k : ℝ) * e k ≤ u k := le_max_right _ _
    exact hsl.sample_lower.quiet_crossing he hw.1 hw.2.1 hl
      (r := M k (a k) - u k) (by simp only [sample]; linarith only [hlu, hpos])
      (by simp only [sample]; linarith only [hw.2.2, hu'])
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! p hp using hN
  have hwin := hdrop.and (eventually_atTop.mpr ⟨N, hp⟩)
  have hp' : Tendsto p atTop atTop :=
    tendsto_atTop_mono' atTop (hwin.mono fun k hk => (Nat.le_add_right _ _).trans hk.2.1) ha
  obtain ⟨t, _, ht, hdist⟩ := h.select_times hp' (hwin.mono fun k hk =>
    ⟨(Nat.add_le_add_right hk.1.1 _).trans hk.2.1, hk.2.2.2.1⟩)
  have hlim : Tendsto (fun k => M k (a k) - M k (p k)) atTop (𝓝 s) := by
    have hlo : Tendsto (fun k => u k - 4 * (L k : ℝ) * e k) atTop (𝓝 s) := by
      simpa only [sub_zero] using hu.sub (hzero 4)
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hu
    · exact hwin.mono fun k hk => by linarith only [hk.2.2.2.2.2]
    · exact hwin.mono fun k hk => by linarith only [hk.2.2.2.2.1]
  have hsmall : Tendsto (fun k => M k (t k) - M k (p k)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hdist
  exact ⟨t, ht, by simpa only [sub_sub_sub_cancel_right, sub_zero] using hlim.sub hsmall⟩

end UniqueCFT.Selection
end
