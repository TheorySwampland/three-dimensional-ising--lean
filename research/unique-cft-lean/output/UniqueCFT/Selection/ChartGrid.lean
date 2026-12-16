module

public import UniqueCFT.Selection.Chart
import Mathlib.Tactic.Linarith

/-! A chart samples a real-time interval on its own grid. The first admissible
time is at bounded distance from the left endpoint. The level spacing is a
fixed positive number, such as the logarithm of an integer scale factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

/-- Labels for admissible initial times, closed under whole chart steps.
The start rule may round the input time to a later admissible time. -/
structure ChartGrid (A : Type*) where
  time : A → ℝ
  start : ℝ → A
  step : ℝ
  step_pos : 0 < step
  shift : A → ℕ → A
  shift_time : ∀ i n, time (shift i n) = time i + n * step
  start_bound : ∃ B : ℝ, ∀ᶠ t in atTop, t ≤ time (start t) ∧ time (start t) ≤ t + B

namespace ChartGrid

variable {A X : Type*} {Y : ℝ → X} {G U : Set X}
variable (g : ChartGrid A)

theorem time_le_shift (i : A) (n : ℕ) : g.time i ≤ g.time (g.shift i n) := by
  rw [g.shift_time]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le)

theorem time_mono (i : A) : Monotone (fun n => g.time (g.shift i n)) := by
  intro n m hnm
  simp only [g.shift_time]
  exact add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hnm) g.step_pos.le) _

/-- Last level before the right endpoint, once the rounded starting time fits. -/
def last (a b : ℝ) : ℕ := ⌊(b - g.time (g.start a)) / g.step⌋₊

theorem last_spec {a b : ℝ} (h : g.time (g.start a) ≤ b) :
    g.time (g.shift (g.start a) (g.last a b)) ≤ b ∧
      b < g.time (g.shift (g.start a) (g.last a b)) + g.step := by
  rw [g.shift_time]
  have hlo := (le_div_iff₀ g.step_pos).mp (Nat.floor_le
    (div_nonneg (sub_nonneg.mpr h) g.step_pos.le))
  have hhi := (div_lt_iff₀ g.step_pos).mp
    (Nat.lt_floor_add_one ((b - g.time (g.start a)) / g.step))
  unfold last
  constructor <;> linarith only [hlo, hhi]

theorem start_late {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    Tendsto (fun j => g.time (g.start (a j))) atTop atTop := by
  obtain ⟨_, h⟩ := g.start_bound
  exact tendsto_atTop_mono' _ ((ha.eventually h).mono fun _ hu => hu.1) ha

theorem start_limit [MetricSpace X] {a : ℕ → ℝ} {x : X} (hs : StableOn Y G)
    (ha : Tendsto a atTop atTop) (hx : x ∈ G) (hy : Tendsto (Y ∘ a) atTop (𝓝 x)) :
    Tendsto (fun j => Y (g.time (g.start (a j)))) atTop (𝓝 x) := by
  obtain ⟨B, h⟩ := g.start_bound
  refine hs a (fun j => g.time (g.start (a j))) x hx ha hy ⟨B, ?_⟩
  filter_upwards [ha.eventually h] with j hj
  rw [abs_of_nonneg (sub_nonneg.mpr hj.1)]
  linarith only [hj.2]

theorem remaining_late {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hab : Tendsto (fun j => b j - a j) atTop atTop) :
    Tendsto (fun j => b j - g.time (g.start (a j))) atTop atTop := by
  obtain ⟨B, h⟩ := g.start_bound
  apply Filter.tendsto_atTop.mpr
  intro c
  filter_upwards [ha.eventually h, hab.eventually_ge_atTop (c+B)] with j hj hj'
  linarith only [hj.2, hj']

theorem last_late {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hab : Tendsto (fun j => b j - a j) atTop atTop) :
    Tendsto (fun j => g.last (a j) (b j)) atTop atTop :=
  tendsto_nat_floor_atTop.comp ((g.remaining_late ha hab).atTop_div_const g.step_pos)

/-- The beginning of a fixed-length restart at the end has the same
limiting state as the right endpoint. -/
theorem suffix_limit [MetricSpace X] {a b : ℕ → ℝ} {y : X} (hs : StableOn Y G) (h : ℕ)
    (ha : Tendsto a atTop atTop) (hab : Tendsto (fun j => b j - a j) atTop atTop)
    (hy : y ∈ G) (hb : Tendsto (Y ∘ b) atTop (𝓝 y)) :
    Tendsto (fun j => Y (g.time (g.shift (g.start (a j)) (g.last (a j) (b j) - h))))
      atTop (𝓝 y) := by
  have hbt : Tendsto b atTop atTop := tendsto_atTop_mono' _
    ((hab.eventually_ge_atTop 0).mono fun _ he => sub_nonneg.mp he) ha
  refine hs b (fun j => g.time (g.shift (g.start (a j)) (g.last (a j) (b j) - h)))
    y hy hbt hb ⟨h * g.step + g.step, ?_⟩
  filter_upwards [(g.last_late ha hab).eventually_ge_atTop h,
    (g.remaining_late ha hab).eventually_ge_atTop 0] with j hj ht
  obtain ⟨hl, hu⟩ := g.last_spec (sub_nonneg.mp ht)
  rw [g.shift_time] at hl hu ⊢
  rw [Nat.cast_sub hj, abs_of_nonpos]
  · linarith only [hu]
  · linarith only [hl, mul_nonneg (Nat.cast_nonneg (α := ℝ) h) g.step_pos.le]

/-- The chart test for confinement includes the whole real-time segment. -/
def Confined (Y : ℝ → X) (U : Set X) (i : A) (k : ℕ) : Prop :=
  ∀ t ∈ Icc (g.time i) (g.time (g.shift i k)), Y t ∈ U

theorem confined_last {a b : ℕ → ℝ} (ha : Tendsto a atTop atTop)
    (hab : Tendsto (fun j => b j - a j) atTop atTop)
    (h : ∀ᶠ j in atTop, ∀ t ∈ Icc (a j) (b j), Y t ∈ U) :
    ∀ᶠ j in atTop, g.Confined Y U (g.start (a j)) (g.last (a j) (b j)) := by
  obtain ⟨_, hstart⟩ := g.start_bound
  filter_upwards [h, ha.eventually hstart, (g.remaining_late ha hab).eventually_ge_atTop 0]
    with j hj hleft hright
  intro t ht
  exact hj t ⟨hleft.1.trans ht.1, ht.2.trans (g.last_spec (sub_nonneg.mp hright)).1⟩

theorem confined_prefix {i : A} {k h : ℕ} (hc : g.Confined Y U i k) (hh : h ≤ k) :
    g.Confined Y U i h :=
  fun t ht => hc t ⟨ht.1, ht.2.trans (g.time_mono i hh)⟩

theorem confined_suffix {i : A} {k h : ℕ} (hc : g.Confined Y U i k) (hh : h ≤ k) :
    g.Confined Y U (g.shift i (k - h)) h := by
  have heq : g.time (g.shift (g.shift i (k - h)) h) = g.time (g.shift i k) := by
    simp only [g.shift_time, Nat.cast_sub hh]
    ring
  intro t ht
  exact hc t ⟨(g.time_le_shift i _).trans ht.1, ht.2.trans heq.le⟩

end ChartGrid
end UniqueCFT.Selection
end
