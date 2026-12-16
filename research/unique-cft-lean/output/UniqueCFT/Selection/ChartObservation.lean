module

public import UniqueCFT.Selection.ChartGrid

/-! Long confined segments ending at a stable limiting state.
The comparison uses only bounded time shifts on the stable set. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology

variable {X A : Type*} [MetricSpace X] {Y : ℝ → X} {G U : Set X}

/-- Labels that start late, stay in one chart for an increasing number of
steps, and end at an observation converging to x. -/
structure AtEndpoint (g : ChartGrid A) (Y : ℝ → X) (U : Set X) (x : X)
    (i : ℕ → A) (k : ℕ → ℕ) : Prop where
  late : Tendsto (g.time ∘ i) atTop atTop
  long : Tendsto k atTop atTop
  stays : ∀ᶠ j in atTop, g.Confined Y U (i j) (k j)
  endpoint : Tendsto (fun j => Y (g.time (g.shift (i j) (k j)))) atTop (𝓝 x)

namespace AtEndpoint

variable {g : ChartGrid A} {i : ℕ → A} {k : ℕ → ℕ} {x : X}

/-- The observing time at the end of the path also diverges. -/
theorem time (h : AtEndpoint g Y U x i k) :
    Tendsto (fun j => g.time (g.shift (i j) (k j))) atTop atTop :=
  tendsto_atTop_mono (fun j => g.time_le_shift (i j) (k j)) h.late

theorem comp (h : AtEndpoint g Y U x i k) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop) :
    AtEndpoint g Y U x (i ∘ n) (k ∘ n) :=
  ⟨h.late.comp hn, h.long.comp hn, hn.eventually h.stays, h.endpoint.comp hn⟩

/-- Trimming a fixed number of layers from the end preserves the state. -/
theorem trim (h : AtEndpoint g Y U x i k) (hs : StableOn Y G) (hx : x ∈ G) (l : ℕ) :
    AtEndpoint g Y U x i (fun j => k j - l) := by
  refine ⟨h.late, ?_, h.stays.mono fun _ hj => g.confined_prefix hj (Nat.sub_le _ _), ?_⟩
  · apply Filter.tendsto_atTop.mpr
    intro m
    filter_upwards [h.long.eventually_ge_atTop (m + l)] with j hj
    omega
  · refine hs (fun j => g.time (g.shift (i j) (k j)))
      (fun j => g.time (g.shift (i j) (k j - l))) x hx h.time h.endpoint
      ⟨l * g.step, ?_⟩
    filter_upwards [h.long.eventually_ge_atTop l] with j hj
    rw [g.shift_time, g.shift_time, Nat.cast_sub hj]
    rw [show g.time (i j) + ((k j : ℝ) - l) * g.step - (g.time (i j) + k j * g.step) =
      -(l * g.step) by ring, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le)]

theorem mem_closure (h : AtEndpoint g Y U x i k) : x ∈ closure U :=
  isClosed_closure.mem_of_tendsto h.endpoint (h.stays.mono fun _ hj =>
    subset_closure (hj _ (right_mem_Icc.mpr (g.time_le_shift _ _))))

end AtEndpoint

/-- Intervals connecting two different limiting states must become long
when the first state is stable under bounded time translations. -/
theorem StableOn.long_of_ne (hs : StableOn Y G) {x y : X} {a b : ℕ → ℝ} (hx : x ∈ G)
    (ha : Tendsto a atTop atTop) (hab : ∀ᶠ j in atTop, a j ≤ b j)
    (hx' : Tendsto (Y ∘ a) atTop (𝓝 x)) (hy' : Tendsto (Y ∘ b) atTop (𝓝 y))
    (hne : x ≠ y) : Tendsto (fun j => b j - a j) atTop atTop := by
  apply Filter.tendsto_atTop.mpr
  intro B
  by_contra h
  obtain ⟨k, hk, hkw⟩ := exists_seq_forall_of_frequently ((not_eventually.mp h).and_eventually hab)
  apply hne
  refine tendsto_nhds_unique (hs (a ∘ k) (b ∘ k) x hx (ha.comp hk) (hx'.comp hk)
    ⟨B, Eventually.of_forall fun n => ?_⟩) (hy'.comp hk)
  simp only [Function.comp_apply]
  rw [abs_of_nonneg (sub_nonneg.mpr (hkw n).2)]
  exact (lt_of_not_ge (hkw n).1).le

/-- For long confined intervals, a subsequence has two long block prefixes
with the same start and the two desired limiting states. -/
theorem ChartGrid.select_endpoints (g : ChartGrid A) (hs : StableOn Y G)
    {x y : X} {a b : ℕ → ℝ} (hx : x ∈ G) (hy : y ∈ G) (ha : Tendsto a atTop atTop)
    (hab : Tendsto (fun j => b j - a j) atTop atTop)
    (hstay : ∀ᶠ j in atTop, ∀ t ∈ Icc (a j) (b j), Y t ∈ U)
    (hx' : Tendsto (Y ∘ a) atTop (𝓝 x)) (hy' : Tendsto (Y ∘ b) atTop (𝓝 y)) :
    ∃ (i : ℕ → A) (k : ℕ → ℕ), (∀ j, j ≤ k j) ∧
      AtEndpoint g Y U x i id ∧ AtEndpoint g Y U y i k := by
  let i := g.start ∘ a
  let k := fun j => g.last (a j) (b j)
  have hi : Tendsto (g.time ∘ i) atTop atTop := g.start_late ha
  have hk : Tendsto k atTop atTop := g.last_late ha hab
  have hconf : ∀ᶠ j in atTop, g.Confined Y U (i j) (k j) := g.confined_last ha hab hstay
  have hright : AtEndpoint g Y U y i k := by
    refine ⟨hi, hk, hconf, ?_⟩
    simpa only [Nat.sub_zero, i, k, Function.comp_apply] using g.suffix_limit hs 0 ha hab hy hy'
  have hstart := g.start_limit hs ha hx hx'
  obtain ⟨ε, _, hpos, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have good (l : ℕ) : ∃ j, l ≤ j ∧ l ≤ k j ∧ g.Confined Y U (i j) (k j) ∧
      dist (Y (g.time (g.shift (i j) l))) x < ε l := by
    have hl : Tendsto (fun j => Y (g.time (g.shift (i j) l))) atTop (𝓝 x) := by
      refine hs (g.time ∘ i) (fun j => g.time (g.shift (i j) l)) x hx hi hstart
        ⟨l * g.step, Eventually.of_forall fun j => ?_⟩
      rw [g.shift_time, Function.comp_apply, add_sub_cancel_left,
        abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le)]
    exact ((eventually_ge_atTop l).and ((hk.eventually_ge_atTop l).and
      (hconf.and (Metric.tendsto_nhds.mp hl _ (hpos l))))).exists
  choose n hn hn' hconf' hnear using good
  have htn : Tendsto n atTop atTop := tendsto_atTop_mono hn tendsto_id
  refine ⟨i ∘ n, k ∘ n, hn', ⟨hi.comp htn, tendsto_id, ?_, ?_⟩, hright.comp htn⟩
  · exact Eventually.of_forall fun j => g.confined_prefix (hconf' j) (hn' j)
  · exact tendsto_iff_dist_tendsto_zero.mpr
      (squeeze_zero (fun _ => dist_nonneg) (fun j => (hnear j).le) hε)

end UniqueCFT.Selection
end
