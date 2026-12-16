module

public import UniqueCFT.Selection.ChartObservation

/-! Finite-memory restart for an orbit observed on a coarser time grid.
A continuous injective observation can compare states in a weaker metric.
Compactness transfers endpoint convergence to the original state space. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {P W : Type*} [MetricSpace P] [MetricSpace W]

/-- A sequence of tightly confined states is identified by successively
longer finite restarts. Compare with each fixed restart depth before
letting the depth tend to infinity. -/
theorem tendsto_of_restarts {z : ℕ → P} {reset : ℕ → ℕ → P} {u : ℕ → P} {p : P}
    {watch : P → W} (hw : Continuous watch) (hi : Function.Injective watch)
    {K : Set P} (hk : IsCompact K) (hz : ∀ᶠ j in atTop, z j ∈ K)
    (hu : Tendsto u atTop (𝓝 p)) (hr : ∀ h, Tendsto (reset h) atTop (𝓝 (u h)))
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hmem : ∀ᶠ h in atTop, ∀ᶠ j in atTop, dist (watch (z j)) (watch (reset h j)) ≤ e h) :
    Tendsto z atTop (𝓝 p) := by
  apply tendsto_of_subseq_tendsto
  intro n hn
  obtain ⟨q, _, k, hk', hq⟩ := hk.tendsto_subseq' (x := z ∘ n) (hn.eventually hz).frequently
  have hn' := hn.comp hk'.tendsto_atTop
  have hle : ∀ᶠ h in atTop, dist (watch q) (watch (u h)) ≤ e h := by
    filter_upwards [hmem] with h hh
    exact le_of_tendsto (((hw.tendsto q).comp hq).dist
      (((hw.tendsto (u h)).comp (hr h)).comp hn')) (hn'.eventually hh)
  have hzero : dist (watch q) (watch p) ≤ 0 := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.dist ((hw.tendsto p).comp hu)) he hle
  obtain rfl := hi (dist_le_zero.mp hzero)
  exact ⟨k, hq⟩

variable {A X : Type*} [MetricSpace X] {Y : ℝ → X} {G U : Set X}

/-- State and restart data for one chart. The starting label i determines
all future states, with a fresh initial condition when the chart is restarted.
Only segments lying in U are subject to these estimates. -/
structure RestartChart (Y : ℝ → X) (G U : Set X) (A P W : Type*)
    [MetricSpace P] [MetricSpace W] where
  grid : ChartGrid A
  state : A → ℕ → P
  ideal : X → ℕ → P
  code : X → P
  watch : P → W
  continuous_watch : Continuous watch
  injective_watch : Function.Injective watch
  injective_code : InjOn code (G ∩ closure U)
  ideal_limit : ∀ x ∈ G ∩ closure U, Tendsto (ideal x) atTop (𝓝 (code x))
  finite_limit : ∀ x ∈ G ∩ closure U, ∀ (i : ℕ → A) (h : ℕ),
    Tendsto (grid.time ∘ i) atTop atTop → Tendsto (Y ∘ grid.time ∘ i) atTop (𝓝 x) →
    (∀ᶠ j in atTop, grid.Confined Y U (i j) h) →
    Tendsto (fun j => state (i j) h) atTop (𝓝 (ideal x h))
  compact : ∃ K : Set P, IsCompact K ∧ ∃ (T : ℝ) (m : ℕ), ∀ i k,
    T ≤ grid.time i → m ≤ k → grid.Confined Y U i k → state i k ∈ K
  memory : ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
    ∀ᶠ h in atTop, ∃ T : ℝ, ∀ i k, T ≤ grid.time i → h ≤ k → grid.Confined Y U i k →
      dist (watch (state i k)) (watch (state (grid.shift i (k - h)) h)) ≤ e h

namespace RestartChart

variable (c : RestartChart Y G U A P W)

/-- When the final state of the underlying orbit tends to a stable point,
the entire block computation converges to its code. -/
theorem endpoint_limit {i : ℕ → A} {k : ℕ → ℕ} {y : X} (hs : StableOn Y G)
    (hy : y ∈ G) (h : AtEndpoint c.grid Y U y i k) :
    Tendsto (fun j => c.state (i j) (k j)) atTop (𝓝 (c.code y)) := by
  let i' := fun l j => c.grid.shift (i j) (k j - l)
  have hy' : y ∈ G ∩ closure U := ⟨hy, h.mem_closure⟩
  have hi := h.late
  have hk := h.long
  have hconf := h.stays
  have htrim := h.trim hs hy
  obtain ⟨K, hk', T, m, hcomp⟩ := c.compact
  obtain ⟨e, he, hmem⟩ := c.memory
  apply tendsto_of_restarts (reset := fun h j => c.state (i' h j) h)
    c.continuous_watch c.injective_watch hk' _ (c.ideal_limit y hy') _ he
  · filter_upwards [hmem] with h hh
    obtain ⟨S, hS⟩ := hh
    filter_upwards [hi.eventually_ge_atTop S, hk.eventually_ge_atTop h, hconf] with j h1 h2 h3
    exact hS (i j) (k j) h1 h2 h3
  · filter_upwards [hi.eventually_ge_atTop T, hk.eventually_ge_atTop m, hconf] with j h1 h2 h3
    exact hcomp (i j) (k j) h1 h2 h3
  · intro h
    refine c.finite_limit y hy' (i' h) h (htrim h).time (htrim h).endpoint ?_
    filter_upwards [hconf, hk.eventually_ge_atTop h] with j hj hk'
    exact c.grid.confined_suffix hj hk'

end RestartChart
end UniqueCFT.Selection
end
