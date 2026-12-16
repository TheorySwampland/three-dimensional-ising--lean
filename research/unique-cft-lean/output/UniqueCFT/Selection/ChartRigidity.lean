module

public import UniqueCFT.Selection.ChartRestart

/-! Endpoint rigidity from finite-memory restarts and a bound on travel
between two states by the sum of their endpoint costs. An additional
error may depend on the initial scale and must vanish at late times. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology

variable {X : Type*} [MetricSpace X]
variable {Y : ℝ → X} {G U : Set X}

namespace RestartChart

variable {A P W Z : Type*} [MetricSpace P] [MetricSpace W]
variable (c : RestartChart Y G U A P W)

/-- Reindex the segments so that the first retained layer has index j.
This diagonal step allows the readout and cost to be continuous just at the codes. -/
theorem matched_subsegments (hs : StableOn Y G) {x y : X} {a b : ℕ → ℝ}
    (hx : x ∈ G ∩ closure U) (hy : y ∈ G ∩ closure U) (ha : Tendsto a atTop atTop)
    (hab : Tendsto (fun j => b j - a j) atTop atTop)
    (hstay : ∀ᶠ j in atTop, ∀ t ∈ Icc (a j) (b j), Y t ∈ U)
    (hx' : Tendsto (Y ∘ a) atTop (𝓝 x)) (hy' : Tendsto (Y ∘ b) atTop (𝓝 y)) :
    ∃ (i : ℕ → A) (k : ℕ → ℕ), Tendsto (c.grid.time ∘ i) atTop atTop ∧
      (∀ᶠ j in atTop, j ≤ k j ∧ c.grid.Confined Y U (i j) (k j)) ∧
      Tendsto (fun j => c.state (i j) j) atTop (𝓝 (c.code x)) ∧
      Tendsto (fun j => c.state (i j) (k j)) atTop (𝓝 (c.code y)) := by
  obtain ⟨i, k, hle, hi, hk⟩ := c.grid.select_endpoints hs hx.1 hy.1 ha hab hstay hx' hy'
  exact ⟨i, k, hi.late, (Eventually.of_forall hle).and hk.stays,
    c.endpoint_limit hs hx.1 hi, c.endpoint_limit hs hy.1 hk⟩

/-- The readout has bounded travel on late chart segments, with an
endpoint cost vanishing on the codes and a possible summable tail loss. -/
def Controls [MetricSpace Z] (f : P → Z) : Prop :=
  ∃ (cost : P → ℝ) (loss : ℝ → ℝ) (T : ℝ) (m : ℕ),
    (∀ x ∈ G ∩ closure U, ContinuousAt f (c.code x) ∧
      ContinuousAt cost (c.code x) ∧ cost (c.code x) = 0) ∧
    Tendsto loss atTop (𝓝 0) ∧
    ∀ (i : A) (l k : ℕ), T ≤ c.grid.time i → m ≤ l → l ≤ k →
      c.grid.Confined Y U i k →
      dist (f (c.state i l)) (f (c.state i k)) ≤
        cost (c.state i l) + cost (c.state i k) + loss (c.grid.time i)

/-- Controlling a family of separating readouts is sufficient for local
rigidity. The bounds and the warm-up time may depend on the readout. -/
theorem endpoint_rigid_of_separating [MetricSpace Z] (hs : StableOn Y G)
    (hsep : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      ∃ f : P → Z, c.Controls f ∧ f (c.code x) ≠ f (c.code y)) :
    EndpointRigid Y G U := by
  intro a b x y hx hy ha hab hx' hy'
  by_contra hne
  have hlong := hs.long_of_ne hx ha (hab.mono fun _ h => h.1) hx' hy' hne
  have hxU : x ∈ G ∩ closure U := ⟨hx, isClosed_closure.mem_of_tendsto hx'
    (hab.mono fun j hj => subset_closure (hj.2 _ (left_mem_Icc.mpr hj.1)))⟩
  have hyU : y ∈ G ∩ closure U := ⟨hy, isClosed_closure.mem_of_tendsto hy'
    (hab.mono fun j hj => subset_closure (hj.2 _ (right_mem_Icc.mpr hj.1)))⟩
  obtain ⟨f, ⟨cost, loss, T, m, hcts, hloss, hbound⟩, hne'⟩ := hsep x hxU y hyU hne
  obtain ⟨i, k, hi, hseg, hl, hr⟩ := c.matched_subsegments hs hxU hyU ha hlong
    (hab.mono fun _ h => h.2) hx' hy'
  obtain ⟨hfx, hcx, hzx⟩ := hcts x hxU
  obtain ⟨hfy, hcy, hzy⟩ := hcts y hyU
  have hdist := (hfx.tendsto.comp hl).dist (hfy.tendsto.comp hr)
  have hcost := ((hcx.tendsto.comp hl).add (hcy.tendsto.comp hr)).add (hloss.comp hi)
  have hle := le_of_tendsto_of_tendsto hdist hcost
    (((hi.eventually_ge_atTop T).and ((eventually_ge_atTop m).and hseg)).mono fun j hj =>
      hbound (i j) j (k j) hj.1 hj.2.1 hj.2.2.1 hj.2.2.2)
  rw [hzx, hzy, add_zero, add_zero] at hle
  exact hne' (dist_le_zero.mp hle)

/-- A uniform path-length estimate in state space gives the endpoint
identity by injectivity of the limiting code. -/
theorem endpoint_rigid (hs : StableOn Y G) (h : c.Controls id) : EndpointRigid Y G U :=
  c.endpoint_rigid_of_separating hs fun _ hx _ hy hne =>
    ⟨id, h, fun eq => hne (c.injective_code hx hy eq)⟩

end RestartChart
end UniqueCFT.Selection
end
