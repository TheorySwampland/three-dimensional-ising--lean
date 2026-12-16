module

public import UniqueCFT.Selection.ChartPosteriorPath
public import UniqueCFT.Selection.ChartReadout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Endpoint comparison for a readout with a contracting posterior error.
The error needs a uniform bound, but no terminal limit or restart
assumption. A fixed number of terminal layers is discarded before
comparing a given pair of distinct states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X A Z : Type*} [MetricSpace X] [MetricSpace Z]
variable {Y : ℝ → X} {G U : Set X} {x y : X}

/-- The grid, finite measurement, tolerance and contraction rate can
depend on the two endpoints. -/
structure PosteriorReadout (A Z : Type*) [MetricSpace Z] (Y : ℝ → X)
    (G U : Set X) (x y : X) where
  grid : ChartGrid A
  power : PowerControl
  energy : A → ℕ → ℝ
  error : A → ℕ → ℝ
  block : A → ℕ → Z
  observable : X → Z
  accuracy : ℝ
  θ : ℝ
  bound : ℝ
  threshold : ℝ
  depth : ℕ
  left : ContinuousAt observable x
  right : ContinuousAt observable y
  separates : accuracy + accuracy < dist (observable x) (observable y)
  reads : ReadsAtScale grid Y U block observable accuracy
  memory : FiniteMemory grid Y G U energy
  nonneg : 0 ≤ θ
  contracts : θ < 1
  bounded : ∀ i n, threshold ≤ grid.time i → depth ≤ n → grid.Confined Y U i n →
    0 ≤ error i n ∧ error i n ≤ bound
  advance : ∀ i n, threshold ≤ grid.time i → depth ≤ n → grid.Confined Y U i (n + 1) →
    power.BackwardStep θ (block i) (energy i) (error i) n

namespace PosteriorReadout

variable (c : PosteriorReadout A Z Y G U x y)

/-- The energy has a power bound regardless of the accuracy of the
posterior readout. Apply the memory lemma to a constant observation. -/
theorem energy_budget :
    HasPowerBudget c.grid Y U c.power c.energy (fun _ _ => (0 : ℝ)) := by
  refine ⟨fun _ => 0, c.threshold, c.depth, tendsto_const_nhds, ?_⟩
  intro i l k ht hm _ hc
  have h (n) (hn : n ∈ Finset.Ico l k) := (c.advance i n ht (hm.trans (Finset.mem_Ico.mp hn).1)
    (c.grid.confined_prefix hc (Finset.mem_Ico.mp hn).2)).estimate
  choose! v hv using h
  refine ⟨v, fun _ => 0, ?_, by simp⟩
  intro n hn
  have hstep := (hv n hn).1
  exact ⟨hstep, by simpa using mul_nonneg c.power.speed hstep.1⟩

/-- Trim a fixed number h of layers from each of the two prefixes.
The resulting distance estimate is independent of the segment length. -/
theorem trimmed_bound (hs : StableOn Y G) (hx : x ∈ G) (hy : y ∈ G)
    {i : ℕ → A} {l k : ℕ → ℕ} (hlk : ∀ j, l j ≤ k j)
    (hl : AtEndpoint c.grid Y U x i l) (hk : AtEndpoint c.grid Y U y i k) (h : ℕ) :
    dist (c.observable x) (c.observable y) ≤ c.accuracy + c.θ ^ h * c.bound + c.accuracy := by
  have hl' := hl.trim hs hx h
  have hk' := hk.trim hs hy h
  obtain ⟨u, hu, hu'⟩ := c.reads.endpoint hs hx c.left hl'
  obtain ⟨v, hv, hv'⟩ := c.reads.endpoint hs hy c.right hk'
  have hpr := c.power.continuous_primitive.tendsto 0
  have hleft := hpr.comp (c.energy_budget.endpoint_zero hs c.memory hx hl')
  have hright := hpr.comp (c.energy_budget.endpoint_zero hs c.memory hy hk)
  have hcost : Tendsto (fun j => c.power.primitive (c.energy (i j) (k j)) -
      c.power.primitive (c.energy (i j) (l j - h)) + c.θ ^ h * c.bound)
      atTop (𝓝 (c.θ ^ h * c.bound)) := by
    simpa only [Function.comp_def, sub_self, zero_add] using
      (hright.sub hleft).add_const (c.θ ^ h * c.bound)
  apply le_of_tendsto_of_tendsto (hu.dist hv)
    ((tendsto_const_nhds.add hcost).add tendsto_const_nhds)
  filter_upwards [hu', hv', hl'.late.eventually_ge_atTop c.threshold,
    hl'.long.eventually_ge_atTop c.depth, hk.long.eventually_ge_atTop h, hk.stays]
    with j hju hjv hjt hjm hjh hjc
  have hlr := Nat.sub_le_sub_right (hlk j) h
  have hrk := Nat.sub_le (k j) h
  have hterm := c.bounded (i j) (k j) hjt (hjm.trans (hlr.trans hrk)) hjc
  have hdist := PowerControl.trimmed_distance c.nonneg c.contracts.le hlr hrk hterm.1
    (fun n hn hn' => c.advance (i j) n hjt (hjm.trans hn) (c.grid.confined_prefix hjc hn'))
  rw [Nat.sub_sub_self hjh] at hdist
  have hdist' := hdist.trans (add_le_add_right
    (mul_le_mul_of_nonneg_left hterm.2 (pow_nonneg c.nonneg h)) _)
  rw [dist_comm] at hjv
  exact (dist_triangle4 (u j) (c.block (i j) (l j - h)) (c.block (i j) (k j - h))
    (v j)).trans (add_le_add (add_le_add hju hdist') hjv)

/-- The finite-accuracy observations exclude this pair of endpoints.
No sequence of terminal posterior errors needs to converge. -/
theorem excludes (hs : StableOn Y G) (hx : x ∈ G) (hy : y ∈ G)
    {i : ℕ → A} {l k : ℕ → ℕ} (hlk : ∀ j, l j ≤ k j)
    (hl : AtEndpoint c.grid Y U x i l) (hk : AtEndpoint c.grid Y U y i k) : False := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one c.nonneg c.contracts).mul_const c.bound
  rw [zero_mul] at hz
  have hle := ge_of_tendsto ((tendsto_const_nhds.add hz).add_const c.accuracy)
    (Eventually.of_forall fun h => c.trimmed_bound hs hx hy hlk hl hk h)
  exact c.separates.not_ge (by simpa using hle)

end PosteriorReadout

/-- A single contracting readout per pair suffices for local endpoint rigidity. -/
theorem endpoint_rigid_of_posterior {A Z : Type*} [MetricSpace Z] (hs : StableOn Y G)
    (hsep : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      Nonempty (PosteriorReadout A Z Y G U x y)) : EndpointRigid Y G U := by
  intro a b x y hx hy ha hab hx' hy'
  by_contra hne
  have hlong := hs.long_of_ne hx ha (hab.mono fun _ h => h.1) hx' hy' hne
  have hxU : x ∈ closure U := isClosed_closure.mem_of_tendsto hx' (hab.mono fun _ hj =>
    subset_closure (hj.2 _ (left_mem_Icc.mpr hj.1)))
  have hyU : y ∈ closure U := isClosed_closure.mem_of_tendsto hy' (hab.mono fun _ hj =>
    subset_closure (hj.2 _ (right_mem_Icc.mpr hj.1)))
  obtain ⟨c⟩ := hsep x ⟨hx, hxU⟩ y ⟨hy, hyU⟩ hne
  obtain ⟨_, _, hle, hl, hr⟩ := c.grid.select_endpoints hs hx hy ha hlong
    (hab.mono fun _ h => h.2) hx' hy'
  exact c.excludes hs hx hy hle hl hr

end UniqueCFT.Selection
end
