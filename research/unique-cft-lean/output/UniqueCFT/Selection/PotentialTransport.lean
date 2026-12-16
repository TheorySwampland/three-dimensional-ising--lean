module

public import UniqueCFT.Selection.Potential
public import Mathlib.Order.Filter.Curry
import Mathlib.Tactic.Linarith

/-! Moving the aperture inside a quiet time window.
Index i represents a fixed aperture. Index k represents the finer aperture
at which quiet times have been selected. The loss along the path is charged
at the current aperture by telescoping a residual error. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

/-- First take the late-time limit j at fixed aperture i. Then let i grow.
The required threshold for j may depend on i. -/
abbrev iteratedTail : Filter (ℕ × ℕ) := (atTop : Filter ℕ).curry atTop

/-- Restricting to the second coordinate recovers an ordinary late-time limit. -/
theorem tendsto_snd_iterated {Z : Type*} {f : ℕ → Z} {l : Filter Z} :
    Tendsto (fun ij => f ij.2) iteratedTail l ↔ Tendsto f atTop l := by
  constructor
  · intro h s hs
    exact eventually_const.mp (eventually_curry_iff.mp (h.eventually (eventually_mem_set.mpr hs)))
  · exact fun h => h.comp (tendsto_snd.mono_left curry_le_prod)

/-- D measures cumulative travel time between apertures. R bounds the
remaining cost from each aperture onward. The path from i to i+1 need
only obey the comparison after the threshold of the terminal table. -/
structure ApertureControl (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) (D R : ℕ → ℝ) : Prop where
  travel : Monotone D
  fit : ∀ᶠ k in atTop, D k - D 0 + 2 ≤ (L k : ℝ)
  nonneg : ∀ i, 0 ≤ R i
  vanish : Tendsto R atTop (𝓝 0)
  order : ∀ᶠ k in atTop, ∀ i < k, ∀ s : ℝ, (T k : ℝ) ≤ s → M (i + 1) s ≤ M i s
  step : ∀ᶠ k in atTop, ∀ i < k, ∀ s : ℝ, (T k : ℝ) ≤ s →
    M i s ≤ M (i + 1) (s + (D (i + 1) - D i)) + (R i - R (i + 1))

variable {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {D R : ℕ → ℝ}

/-- Compare fixed and moving tables by transporting the former to the latter.
Only the initial residual R i is paid, regardless of the number of steps. -/
theorem ApertureControl.compare (h : ApertureControl M T L D R) :
    ∀ᶠ k in atTop, ∀ i ≤ k, ∀ s : ℝ, (T k : ℝ) ≤ s →
      M k s ≤ M i s ∧ M i s ≤ M k (s + (D k - D i)) + R i := by
  filter_upwards [h.order, h.step] with k ho hp
  intro i hi s hs
  have hiter (n : ℕ) (hin : i ≤ n) (hn : n ≤ k) :
      M n s ≤ M i s ∧ M i s ≤ M n (s + (D n - D i)) + (R i - R n) := by
    induction n, hin using Nat.le_induction with
    | base => simp
    | succ n hin ih =>
      obtain ⟨ha, hb⟩ := ih (Nat.le_of_succ_le hn)
      have htime : (T k : ℝ) ≤ s + (D n - D i) :=
        hs.trans (le_add_of_nonneg_right (sub_nonneg.mpr (h.travel hin)))
      have hmove := hp n hn _ htime
      rw [show s + (D n - D i) + (D (n + 1) - D n) = s + (D (n + 1) - D i) by ring] at hmove
      exact ⟨(ho n hn s hs).trans ha, by linarith only [hb, hmove]⟩
  obtain ⟨ha, hb⟩ := hiter k hi le_rfl
  exact ⟨ha, by linarith only [hb, h.nonneg k]⟩

variable {k : ℕ → ℕ} {t : ℕ → ℝ}

/-- At any fixed aperture the centered comparison costs at most R i plus
an arbitrarily small error, uniformly for shifts of size at most two. -/
theorem ApertureControl.fixed_window (h : ApertureControl M T L D R)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    (i : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s : ℝ, |s - t j| ≤ 2 →
      |M i s - M (k j) (t j)| < R i + ε := by
  filter_upwards [hk.eventually h.compare, hk.eventually h.fit, hk.eventually (eventually_ge_atTop i),
    ht.late, ht.flat ε hε] with j hj hf hi hlate hflat
  intro s hs
  have hmove : 0 ≤ D (k j) - D i := sub_nonneg.mpr (h.travel hi)
  have hfit : D (k j) - D i + 2 ≤ (L (k j) : ℝ) := by linarith only [hf, h.travel (Nat.zero_le i)]
  have hlate' : (T (k j) : ℝ) ≤ s := by linarith only [hlate, hfit, hmove, (abs_le.mp hs).1]
  obtain ⟨ha, hb⟩ := hj i hi s hlate'
  have h₁ := hflat s (by linarith only [hs, hfit, hmove])
  have h₂ := hflat (s + (D (k j) - D i)) (abs_le.mpr
    ⟨by linarith only [(abs_le.mp hs).1, hfit, hmove],
      by linarith only [(abs_le.mp hs).2, hfit]⟩)
  exact abs_lt.mpr ⟨by linarith only [ha, (abs_lt.mp h₁).1, h.nonneg i],
    by linarith only [hb, (abs_lt.mp h₂).2]⟩

/-- The iterated error vanishes, with a late-time threshold allowed to
depend on the fixed aperture. This is weaker than convergence on the
product filter and does not require a rate in the fixed-aperture limit. -/
theorem ApertureControl.iterated_window (h : ApertureControl M T L D R)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ ij in iteratedTail, ∀ s : ℝ, |s - t ij.2| ≤ 2 →
      |M ij.1 s - M (k ij.2) (t ij.2)| < ε := by
  apply eventually_curry_iff.mpr
  filter_upwards [h.vanish.eventually (gt_mem_nhds (half_pos hε))] with i hi
  filter_upwards [h.fixed_window hk ht i (half_pos hε)] with j hj
  exact fun s hs => (hj s hs).trans (by linarith only [hi])

/-- Table replacement at the center of each quiet window. -/
theorem ApertureControl.iterated_error (h : ApertureControl M T L D R)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t) :
    Tendsto (fun ij => |M ij.1 (t ij.2) - M (k ij.2) (t ij.2)|) iteratedTail (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.iterated_window hk ht hε] with ij hij
  simpa only [Real.dist_eq, sub_zero, abs_abs] using hij (t ij.2) (by simp)

/-- Dissipation at a fixed aperture vanishes in the same iterated limit
if it contributes a comparable amount to the derivative for one unit of
time. The residual lower-slope error is paid only at the fixed aperture. -/
theorem ApertureControl.dissipation (h : ApertureControl M T L D R)
    (hk : Tendsto k atTop atTop) (ht : QuietSequence M T L k t)
    {e : ℕ → ℝ} (hM : PotentialControl M T L e)
    {Z : ℕ → ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hnonneg : ∀ᶠ i in atTop, ∀ s : ℝ, (T i : ℝ) ≤ s → 0 ≤ Z i s)
    (hlower : ∀ᶠ i in atTop, ∀ s : ℝ, (T i : ℝ) ≤ s →
      ∀ u ∈ Ioo s (s + 1), a * Z i s - e i ≤ deriv (M i) u) :
    Tendsto (fun ij => Z ij.1 (t ij.2)) iteratedTail (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hsmall : 0 < a * ε / 4 := by positivity
  apply eventually_curry_iff.mpr
  filter_upwards [hM.slope, hM.tendsto_loss.eventually (gt_mem_nhds hsmall), hnonneg, hlower,
    eventually_curry_iff.mp (h.iterated_window hk ht hsmall)] with i hi he hn hl hwin
  filter_upwards [ht.time.eventually (eventually_ge_atTop (T i : ℝ)), hwin] with j hj hw
  have hd := hi.growth hj (le_add_of_nonneg_right zero_le_one) (hl _ hj)
  rw [add_sub_cancel_left, mul_one] at hd
  have h₀ := hw (t j) (by simp)
  have h₁ := hw (t j + 1) (by simp)
  change dist (Z i (t j)) 0 < ε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hn _ hj)]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [hd, he, (abs_lt.mp h₀).1, (abs_lt.mp h₁).2, hsmall]

end UniqueCFT.Selection
end
