module

public import UniqueCFT.Entropy.WordNet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short-pulse and cap bounds

The short-period estimate has three finite-arm contributions and one
signed cap correction. For a fixed arm multiplier only the initial
straight-arm slope is needed to make the normalized cost vanish.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

open Filter Topology

variable {d : Path → Path → ℝ} {I : Path → ℝ} {h b K : ℝ} {F : ℝ → ℝ}

/-- The coarse cap estimate is linear in the number of pulses at fixed
step geometry. -/
structure LinearCap (I : Path → ℝ) (K : ℝ) : Prop where
  nonneg : 0 ≤ K
  bound : ∀ w : PulseWord, Pure w → |I (pulses w)| ≤ K * (1 + w.length : ℝ)

theorem LinearCap.quadratic (hk : LinearCap I K) : Quadratic (I ∘ pulses) := by
  refine ⟨2*K, 1, ?_⟩
  intro w hw hn
  have he : (1 : ℝ) ≤ w.length := by exact_mod_cast hn
  refine (hk.bound _ hw).trans ?_
  rw [mul_comm 2 K, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hk.nonneg
  nlinarith only [he]

def capRate (I : Path → ℝ) (h : ℝ) (m : ℕ) : ℝ :=
  I (pulses (longBlock m)) / (4*m*h)

theorem LinearCap.rate_bounded (hk : LinearCap I K) (hh : 0 < h) :
    IsBoundedUnder (· ≤ ·) atTop (capRate I h) := by
  apply isBoundedUnder_of_eventually_le (a := 2*K/h)
  filter_upwards [eventually_ge_atTop 1] with m hm
  have he : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn : (0 : ℝ) < m := lt_of_lt_of_le zero_lt_one he
  have hu := (le_abs_self _).trans (hk.bound _ (pure_longBlock m))
  rw [length_longBlock, Nat.cast_mul, Nat.cast_ofNat] at hu
  rw [capRate]
  field_simp
  linarith only [hu, hk.nonneg, mul_le_mul_of_nonneg_left he hk.nonneg]

theorem LinearCap.upper (hk : LinearCap I K) (hh : 0 < h)
    (hl : limsup (capRate I h) atTop ≤ b) : CapUpper I h b := by
  intro ε hε
  exact (eventually_lt_of_limsup_lt (hl.trans_lt (lt_add_of_pos_right b hε))
    (hk.rate_bounded hh)).mono (fun _ hu => hu.le)

/-- The two equal finite straight arms have cost `2 F(t) - F(2t)`. -/
def shortCost (F : ℝ → ℝ) (t : ℝ) : ℝ := 2 * F t - F (2*t)

/-- The short-period input uses only the three successive cuts of this
particular period, each with a uniform finite-arm comparison. -/
structure Short (d : Path → Path → ℝ) (I : Path → ℝ) (F : ℝ → ℝ) (t e : ℝ) : Prop where
  first : d [.pulse true] [.pulse false, .pulse false, .pulse true] ≤ shortCost F t + e
  second : d [.pulse false] [.pulse false, .pulse true] ≤ shortCost F t + e
  third : d [.pulse false] [.pulse true] ≤ shortCost F t + e
  cap : |I (pulses period)| ≤ e

theorem Short.period (hd : MergeLaw d) {t e : ℝ} (hs : Short d I F t e) :
    |net d I (pulses PulseWord.period)| ≤ 3 * shortCost F t + 4 * e := by
  have hc : cost d (pulses PulseWord.period) =
      cost d [.pulse true] + d [.pulse false] [.pulse true] +
        d [.pulse false] [.pulse false, .pulse true] +
        d [.pulse true] [.pulse false, .pulse false, .pulse true] := rfl
  rw [hd.cost_singleton] at hc
  rw [net]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (hd.cost_nonneg _)]
  linarith only [hc, hs.first, hs.second, hs.third, hs.cap]

theorem rate_at_mul {c : ℝ} {s : ℕ → ℝ}
    (hf : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 c))
    (hs : Tendsto s atTop (𝓝[>] 0)) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => F (k * s n) / (k * s n)) atTop (𝓝 c) := by
  obtain ⟨hz, hp⟩ := tendsto_nhdsWithin_iff.mp hs
  have ht : Tendsto (fun n => k * s n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using hz.const_mul k, ?_⟩
    exact hp.mono (fun _ hn => mul_pos hk hn)
  exact hf.comp ht

theorem shortCost_tendsto {c : ℝ} {s : ℕ → ℝ}
    (hf : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 c))
    (hs : Tendsto s atTop (𝓝[>] 0)) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => shortCost F (k * s n) / s n) atTop (𝓝 0) := by
  have h₁ := rate_at_mul hf hs hk
  have h₂ := rate_at_mul hf hs (show 0 < 2*k by positivity)
  have h₃ := (h₁.sub h₂).const_mul (2*k)
  rw [sub_self, mul_zero] at h₃
  refine h₃.congr' ?_
  filter_upwards [(tendsto_nhdsWithin_iff.mp hs).2] with n hn
  have hp : 0 < s n := hn
  rw [shortCost, mul_assoc 2 k]
  field_simp

/-- The complete signed period cost is little-oh of the step length. -/
theorem period_tendsto {c k : ℝ} {s e : ℕ → ℝ}
    {D : ℕ → Path → Path → ℝ} {Z : ℕ → Path → ℝ}
    (hf : Tendsto (fun t => F t / t) (𝓝[>] 0) (𝓝 c))
    (hs : Tendsto s atTop (𝓝[>] 0)) (hk : 0 < k)
    (he : Tendsto (fun n => e n / s n) atTop (𝓝 0))
    (hd : ∀ᶠ n in atTop, MergeLaw (D n))
    (ha : ∀ᶠ n in atTop, Short (D n) (Z n) F (k * s n) (e n)) :
    Tendsto (fun n => net (D n) (Z n) (pulses period) / (4 * s n)) atTop (𝓝 0) := by
  have hu := ((shortCost_tendsto hf hs hk).const_mul (3/4 : ℝ)).add he
  rw [mul_zero, zero_add] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (show Tendsto _ atTop (𝓝 (0 : ℝ)) by
    simpa only [neg_zero] using hu.neg) hu
  all_goals
    filter_upwards [hd, ha, (tendsto_nhdsWithin_iff.mp hs).2] with n hd' ha' hs'
    have hp : 0 < s n := hs'
    have hb := abs_le.mp (ha'.period hd')
    field_simp
    simp only [mul_comm k (s n)] at hb ⊢
    linarith only [hb.1, hb.2]

end UniqueCFT.Entropy.PulseWord.Path
end
