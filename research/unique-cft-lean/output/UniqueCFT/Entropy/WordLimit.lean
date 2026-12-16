module

public import UniqueCFT.Entropy.WordInsert
public import UniqueCFT.Entropy.WordShort
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Net loss after the three limits

First increase the number of periods with the pulse geometry fixed.
Then shrink the step at fixed mean speed and physical arm length.
Finally take the sequence of mean speeds approaching the cone. There
is no interchange of limits or uniformity in the speed parameter.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Path

open Filter Topology
open scoped ENNReal
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Gain H} {d : Path → Path → ℝ} {I : Path → ℝ} {F : ℝ → ℝ} {h b c q t : ℝ}

/-- Fixed geometry after the long-path estimate. -/
structure Fixed (d : Path → Path → ℝ) (I : Path → ℝ) (F : ℝ → ℝ) (h b : ℝ) : Prop where
  merge : MergeLaw d
  replace : Local (net d I)
  growth : Growth (net d I ∘ pulses)
  flat : FlatRule d I h F
  cap : CapUpper I h b

/-- Construct the fixed-geometry input from the two-slice realization and
the estimates on individual merges and cap costs. -/
theorem Fixed.of_openings {D : Path → Path → ℝ≥0∞} (hg : G.Chain) (hs : G.Symmetric)
    (hd : G.Dual) (hc : G.cut.Realizes D) (hf : ∀ p q, D p q ≠ ⊤)
    (he : d = fun p q => (D p q).toReal) (ho : Openings G d I)
    {K C : ℝ} (hK : 0 ≤ K) (hb : ∀ (p : Path) (i : Stroke), d p [i] ≤ K * (1 + p.length : ℝ))
    (hi : LinearCap I C) (hr : FlatRule d I h F) (hh : 0 < h)
    (hu : limsup (capRate I h) atTop ≤ b) : Fixed d I F h b := by
  have hm : MergeLaw d := he.symm ▸ hg.mergeLaw hs hc hf
  exact ⟨hm, Openings.local ho hg hd hm, (quadratic_net hm hK hb hi.quadratic).growth,
    hr, hi.upper hh hu⟩

theorem Fixed.arm_bound (hf : Fixed d I F h b) (hh : 0 < h)
    (m : ℕ) (hm : 0 < m) (hs : arm d true m = arm d false m) :
    arm d true m ≤ (F (4*h) / (4*h) + net d I (pulses period) / (4*h) + b) *
      (2 * (m*h)) := by
  rw [← mul_assoc (2 : ℝ) m h]
  exact (div_le_iff₀ (by positivity : 0 < (2 : ℝ) * m * h)).mp
    (hf.flat.arm_le hf.merge hf.replace hf.growth hh hf.cap m hm hs)

/-- One shrinking-step family for a fixed speed.
`q` is the observed constant-speed two-arm loss. The last field is a
one-sided interior-test comparison, so no convergence of the arm
algebras from above is required. -/
structure PulseLimit (F : ℝ → ℝ) (t b q : ℝ) where
  step : ℕ → ℝ
  count : ℕ → ℕ
  D : ℕ → Path → Path → ℝ
  Z : ℕ → Path → ℝ
  error : ℕ → ℝ
  cap : ℕ → ℝ
  k : ℝ
  positive : 0 < k
  small : Tendsto step atTop (𝓝[>] 0)
  many : ∀ᶠ n in atTop, 0 < count n
  length : Tendsto (fun n => count n * step n) atTop (𝓝 t)
  cap_limit : Tendsto cap atTop (𝓝 b)
  negligible : Tendsto (fun n => error n / step n) atTop (𝓝 0)
  fixed : ∀ᶠ n in atTop, Fixed (D n) (Z n) F (step n) (cap n)
  short : ∀ᶠ n in atTop, Short (D n) (Z n) F (k * step n) (error n)
  reflect : ∀ᶠ n in atTop, arm (D n) true (count n) = arm (D n) false (count n)
  interior : ∀ a : ℝ, a < q → ∀ᶠ n in atTop, a < arm (D n) true (count n)

theorem PulseLimit.bound (p : PulseLimit F t b q) (ht : 0 < t)
    (hf : Tendsto (fun u => F u / u) (𝓝[>] 0) (𝓝 c)) : q / (2*t) ≤ c + b := by
  have he := period_tendsto hf p.small p.positive p.negligible
    (p.fixed.mono fun _ e => e.merge) p.short
  have hu := (((rate_at_mul hf p.small (by positivity : (0 : ℝ) < 4)).add he).add
    p.cap_limit).mul (p.length.const_mul 2)
  rw [add_zero] at hu
  apply (div_le_iff₀ (by positivity : 0 < 2*t)).mpr
  by_contra! hq
  obtain ⟨a, ha, ha'⟩ := exists_between hq
  apply (not_le.mpr ha)
  apply ge_of_tendsto hu
  filter_upwards [p.fixed, p.reflect, p.many, (tendsto_nhdsWithin_iff.mp p.small).2,
    p.interior a ha'] with n hfix hr hm hs hl
  exact hl.le.trans (hfix.arm_bound hs (p.count n) hm hr)

/-- The net loss bound, including the full strip rate `i`. The speed
error is allowed to vary arbitrarily provided it tends to zero. -/
theorem net_bound (ht : 0 < t) (hf : Tendsto (fun u => F u / u) (𝓝[>] 0) (𝓝 c))
    {i g : ℝ} (hc : c ≤ g) {δ loss : ℕ → ℝ}
    (he : Tendsto δ atTop (𝓝 0)) (hn : ∀ᶠ n in atTop, 0 ≤ loss n)
    (hp : ∀ᶠ n in atTop, Nonempty (PulseLimit F t (-i + δ n) (loss n))) :
    0 ≤ limsup (fun n => loss n / (2*t)) atTop ∧
    limsup (fun n => loss n / (2*t)) atTop ≤ c - i ∧ c - i ≤ g - i := by
  have hu : Tendsto (fun n => c + (-i + δ n)) atTop (𝓝 (c - i)) := by
    simpa [sub_eq_add_neg] using (he.const_add (-i)).const_add c
  have hz : ∀ᶠ n in atTop, 0 ≤ loss n / (2*t) :=
    hn.mono (fun _ h => div_nonneg h (by positivity))
  have hb : ∀ᶠ n in atTop, loss n / (2*t) ≤ c + (-i + δ n) :=
    hp.mono (fun _ h => h.elim fun p => p.bound ht hf)
  have hbound : IsBoundedUnder (· ≤ ·) atTop (fun n => loss n / (2*t)) := by
    apply isBoundedUnder_of_eventually_le (a := c - i + 1)
    filter_upwards [hb, hu.eventually_lt_const (lt_add_one _)] with n h₁ h₂
    exact h₁.trans h₂.le
  exact ⟨le_limsup_of_frequently_le hz.frequently hbound,
    (limsup_le_limsup hb (isCoboundedUnder_le_of_eventually_le atTop hz)
      hu.isBoundedUnder_le).trans_eq hu.limsup_eq, sub_le_sub hc le_rfl⟩

end UniqueCFT.Entropy.PulseWord.Path
end
