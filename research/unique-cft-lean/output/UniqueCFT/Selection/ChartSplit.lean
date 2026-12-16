module

public import UniqueCFT.Selection.ChartReadout
public import UniqueCFT.Selection.ChartHyperbolic

/-! From perturbed hyperbolic inequalities at single block steps to the
endpoint identity for a real-time trajectory. The energy needs finite
memory only along chart segments reaching stable points. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology BigOperators

variable {A X : Type*} [MetricSpace X] {Y : ℝ → X} {G U : Set X}

omit [MetricSpace X] in
/-- The split energy controls observed travel, including an additional
error on each step with a uniform tail estimate. -/
theorem SplitControl.has_power_budget {Z : Type*} [MetricSpace Z]
    (d : SplitControl) {g : ChartGrid A} (q : A → ℕ → SplitState) (z : A → ℕ → Z)
    {T : ℝ} {m : ℕ} {residual : A → ℕ → ℝ} {loss : ℝ → ℝ}
    (hloss : Tendsto loss atTop (𝓝 0))
    (htail : ∀ i l k, T ≤ g.time i → m ≤ l → l ≤ k → g.Confined Y U i k →
      ∑ n ∈ Finset.Ico l k, |residual i n| ≤ loss (g.time i))
    (hstep : ∀ i n, T ≤ g.time i → m ≤ n → g.Confined Y U i (n + 1) →
      d.Advance (q i n) (q i (n + 1)) ∧
      dist (z i n) (z i (n + 1)) ≤ d.B * (q i n).size + |residual i n|) :
    HasPowerBudget g Y U d.power (fun i n => (q i n).energy) z := by
  refine ⟨loss, T, m, hloss, ?_⟩
  intro i l k hT hm hlk hc
  refine ⟨fun n => (q i n).size, residual i, ?_, htail i l k hT hm hlk hc⟩
  intro n hn
  obtain ⟨hs, hz⟩ := hstep i n hT (hm.trans (Finset.mem_Ico.mp hn).1)
    (g.confined_prefix hc (Finset.mem_Ico.mp hn).2)
  exact ⟨d.step hs, hz⟩

/-- Data at a pair of distinct observations. The grid, observed quantity
and block bounds may vary with that pair. -/
structure SplitReadout (A Z : Type*) [MetricSpace Z] (Y : ℝ → X)
    (G U : Set X) (x y : X) where
  grid : ChartGrid A
  state : A → ℕ → SplitState
  control : SplitControl
  observable : X → Z
  block : A → ℕ → Z
  accuracy : ℝ
  threshold : ℝ
  depth : ℕ
  left : ContinuousAt observable x
  right : ContinuousAt observable y
  separates : accuracy + accuracy < dist (observable x) (observable y)
  reads : ReadsAtScale grid Y U block observable accuracy
  memory : FiniteMemory grid Y G U (fun i n => (state i n).energy)
  advance : ∀ i n, threshold ≤ grid.time i → depth ≤ n → grid.Confined Y U i (n + 1) →
    control.Advance (state i n) (state i (n + 1)) ∧
    dist (block i n) (block i (n + 1)) ≤ control.B * (state i n).size

/-- Local reduction to one finite-accuracy readout for each pair.
No state-space injectivity or center-manifold assumption is required. -/
theorem endpoint_rigid_of_split {A Z : Type*} [MetricSpace Z] (hs : StableOn Y G)
    (h : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      Nonempty (SplitReadout A Z Y G U x y)) : EndpointRigid Y G U := by
  apply endpoint_rigid_of_readouts (A := A) (Z := Z) hs
  intro x hx y hy hne
  obtain ⟨c⟩ := h x hx y hy hne
  refine ⟨c.grid, c.block, c.observable, c.accuracy, c.control.power,
    fun i n => (c.state i n).energy, c.left, c.right, c.separates, c.reads, ?_, c.memory⟩
  refine c.control.has_power_budget c.state c.block (T := c.threshold) (m := c.depth)
    (residual := fun _ _ => 0) (loss := fun _ => 0) tendsto_const_nhds (by simp) ?_
  intro i n ht hm hc
  simpa using c.advance i n ht hm hc

end UniqueCFT.Selection
end
