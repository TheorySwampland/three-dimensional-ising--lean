module

public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Sequences

/-! Sequential compactness at large times and the set of all limiting states.
No continuity at a fixed finite time is required. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- All limits reached along real times tending to positive infinity. -/
def clusterSet (Y : ℝ → X) : Set X :=
  {x | ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧ Tendsto (Y ∘ t) atTop (𝓝 x)}

/-- Any sequence of late observations admits a convergent subsequence. -/
def CompactTail (Y : ℝ → X) : Prop :=
  ∀ t : ℕ → ℝ, Tendsto t atTop atTop →
    ∃ (k : ℕ → ℕ) (x : X), StrictMono k ∧ Tendsto (Y ∘ t ∘ k) atTop (𝓝 x)

/-- Time displacements tending to zero preserve all limiting states. -/
def StableTail (Y : ℝ → X) : Prop :=
  ∀ (t s : ℕ → ℝ) (x : X), Tendsto t atTop atTop → Tendsto (Y ∘ t) atTop (𝓝 x) →
    Tendsto (fun j => s j - t j) atTop (𝓝 0) → Tendsto (Y ∘ s) atTop (𝓝 x)

variable {Y : ℝ → X} {x : X}

/-- Every neighborhood of a limiting state is visited at arbitrarily late times. -/
theorem frequently_of_mem_clusterSet (hx : x ∈ clusterSet Y) {p : X → Prop}
    (hp : ∀ᶠ y in 𝓝 x, p y) : ∃ᶠ t in atTop, p (Y t) := by
  obtain ⟨t, ht, hY⟩ := hx
  exact ht.frequently (hY.eventually hp).frequently

/-- Extraction with the limiting state recorded in the cluster set. -/
theorem CompactTail.extract (h : CompactTail Y) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ∃ x ∈ clusterSet Y, ∃ k : ℕ → ℕ, StrictMono k ∧ Tendsto (Y ∘ t ∘ k) atTop (𝓝 x) := by
  obtain ⟨k, x, hk, hx⟩ := h t ht
  exact ⟨x, ⟨t ∘ k, ht.comp hk.tendsto_atTop, hx⟩, k, hk, hx⟩

/-- A compact tail always has at least one limiting state. -/
theorem CompactTail.cluster_nonempty (h : CompactTail Y) : (clusterSet Y).Nonempty := by
  obtain ⟨x, hx, _⟩ := h.extract (tendsto_natCast_atTop_atTop (R := ℝ))
  exact ⟨x, hx⟩

/-- A sequence of limiting states can be shadowed by late observations
to accuracy tending to zero. -/
theorem exists_time_approximation {u : ℕ → X} (hu : ∀ n, u n ∈ clusterSet Y) :
    ∃ t : ℕ → ℝ, Tendsto t atTop atTop ∧
      Tendsto (fun n => dist (Y (t n)) (u n)) atTop (𝓝 0) := by
  obtain ⟨ε, _, hp, hε⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have he (n : ℕ) : ∃ t : ℝ, (n : ℝ) ≤ t ∧ dist (Y t) (u n) < ε n :=
    frequently_atTop.mp (frequently_of_mem_clusterSet (hu n)
      (p := fun y => dist y (u n) < ε n) (ball_mem_nhds (u n) (hp n))) n
  choose t ht hd using he
  exact ⟨t, tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε
      (fun _ => dist_nonneg) (fun n => (hd n).le)⟩

/-- Compactness of the limiting states only needs compactness along
diverging times, even when the ambient metric space is incomplete. -/
theorem CompactTail.cluster_compact (h : CompactTail Y) : IsCompact (clusterSet Y) := by
  apply isCompact_iff_isSeqCompact.mpr
  intro u hu
  obtain ⟨t, ht, hd⟩ := exists_time_approximation hu
  obtain ⟨q, hq, k, hk, hy⟩ := h.extract ht
  exact ⟨q, hq, k, hk, hy.congr_dist (hd.comp hk.tendsto_atTop)⟩

/-- A continuous observable constant on the cluster set converges on the whole tail. -/
theorem CompactTail.tendsto_of_constant_on_cluster {Z : Type*} [TopologicalSpace Z]
    (h : CompactTail Y) {f : X → Z} {z : Z} (hf : Continuous f)
    (hz : ∀ x ∈ clusterSet Y, f x = z) : Tendsto (f ∘ Y) atTop (𝓝 z) := by
  apply tendsto_of_subseq_tendsto
  intro t ht
  obtain ⟨x, hx, k, _, hy⟩ := h.extract ht
  refine ⟨k, ?_⟩
  rw [← hz x hx]
  exact (hf.tendsto x).comp hy

/-- Distance to the cluster set tends to zero. -/
theorem CompactTail.tendsto_infDist (h : CompactTail Y) :
    Tendsto (fun t => infDist (Y t) (clusterSet Y)) atTop (𝓝 0) :=
  h.tendsto_of_constant_on_cluster (continuous_infDist_pt _) fun _ hx => infDist_zero_of_mem hx

/-- A compact tail with a unique cluster point converges to it. -/
theorem CompactTail.tendsto_of_unique (h : CompactTail Y)
    (hu : ∀ y ∈ clusterSet Y, y = x) : Tendsto Y atTop (𝓝 x) :=
  h.tendsto_of_constant_on_cluster continuous_id hu

/-- Under relative compactness and agreement of all subsequential limits,
the full real-time limit exists. -/
theorem CompactTail.tendsto_of_subsingleton (h : CompactTail Y)
    (hu : (clusterSet Y).Subsingleton) : ∃ x : X, Tendsto Y atTop (𝓝 x) := by
  obtain ⟨x, hx⟩ := h.cluster_nonempty
  exact ⟨x, h.tendsto_of_unique fun _ hy => hu hy hx⟩

end UniqueCFT.Selection
