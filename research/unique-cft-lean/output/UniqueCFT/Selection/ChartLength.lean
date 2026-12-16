module

public import UniqueCFT.Selection.ChartPower
public import UniqueCFT.Selection.ChartRigidity
import Mathlib.Tactic.Linarith

/-! Short paths on a chart. A one-step quadratic energy inequality bounds a
whole segment by its two endpoint costs. This applies to the state itself or
to a family of scalar observations with summable per-step errors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology BigOperators

variable {Z : Type*} [MetricSpace Z]

namespace RestartChart

variable {A P W X : Type*} [MetricSpace P] [MetricSpace W] [MetricSpace X]
variable {Y : ℝ → X} {G U : Set X} (c : RestartChart Y G U A P W)

/-- It suffices to check the energy and speed inequalities on late segments
after a fixed warm-up. The allowance for total error tends to zero as the
initial time grows, uniformly in the number of steps. -/
theorem controls_of_power (d : PowerControl) (f : P → Z) (E : P → ℝ)
    (hE : ∀ x ∈ G ∩ closure U, ContinuousAt f (c.code x) ∧ ContinuousAt E (c.code x) ∧
      E (c.code x) = 0)
    {loss : ℝ → ℝ} (hloss : Tendsto loss atTop (𝓝 0))
    {T : ℝ} {m : ℕ}
    (hstep : ∀ (i : A) (l k : ℕ), T ≤ c.grid.time i → m ≤ l → l ≤ k →
      c.grid.Confined Y U i k → ∃ v r : ℕ → ℝ,
        d.Segment (f ∘ c.state i) (E ∘ c.state i) v r l k ∧
        ∑ n ∈ Finset.Ico l k, |r n| ≤ loss (c.grid.time i)) :
    c.Controls f := by
  refine ⟨fun z => |d.primitive (E z)|, loss, T, m, ?_, hloss, ?_⟩
  · intro x hx
    obtain ⟨hf, hcont, heq⟩ := hE x hx
    exact ⟨hf, (d.continuous_primitive.continuousAt.comp hcont).abs, by simp [heq]⟩
  · intro i l k hT hm hlk hc
    obtain ⟨v, r, h, hr⟩ := hstep i l k hT hm hlk hc
    have hbound := (dist_le_Ico_sum_dist (f ∘ c.state i) hlk).trans (d.path_length hlk h)
    refine hbound.trans (add_le_add ?_ hr)
    simp only [Function.comp_apply]
    linarith only [le_abs_self (d.primitive (E (c.state i k))),
      neg_le_abs (d.primitive (E (c.state i l)))]

/-- Pure state-space estimate without an error term. The scale v can be
chosen independently at each step and need not be a function of the state. -/
theorem endpoint_rigid_of_power (hs : StableOn Y G) (d : PowerControl) (E : P → ℝ)
    (hE : ∀ x ∈ G ∩ closure U, ContinuousAt E (c.code x) ∧ E (c.code x) = 0)
    {T : ℝ} {m : ℕ}
    (hstep : ∀ (i : A) (n : ℕ), T ≤ c.grid.time i → m ≤ n →
      c.grid.Confined Y U i (n + 1) → ∃ v : ℝ,
        d.Step (E (c.state i n)) (E (c.state i (n + 1))) v ∧
        dist (c.state i n) (c.state i (n + 1)) ≤ d.c * v) : EndpointRigid Y G U := by
  apply c.endpoint_rigid hs
  refine c.controls_of_power d id E (fun x hx => ⟨continuousAt_id, hE x hx⟩)
    (T := T) (m := m) (loss := fun _ => 0) tendsto_const_nhds ?_
  intro i l k hT hm hlk hc
  have h (n) (hn : n ∈ Finset.Ico l k) :=
    hstep i n hT (hm.trans (Finset.mem_Ico.mp hn).1)
      (c.grid.confined_prefix hc (Finset.mem_Ico.mp hn).2)
  choose! v hv using h
  refine ⟨v, fun _ => 0, ?_, by simp⟩
  intro n hn
  exact ⟨(hv n hn).1, by simpa using (hv n hn).2⟩

end RestartChart
end UniqueCFT.Selection
end
