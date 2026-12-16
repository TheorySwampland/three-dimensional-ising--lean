module

public import UniqueCFT.Selection.ChartMemory

/-! A fixed finite local observation may approximate a separating readout at
a nearby scale. Only a single accuracy is required to distinguish a given
pair of limits. In particular the delay may depend on that accuracy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X A Z : Type*} [MetricSpace X] [MetricSpace Z]
variable {Y : ℝ → X} {G U : Set X} {g : ChartGrid A}

/-- A readout of a block path agrees with a field observable to within ε.
Its observation time may differ from the last block time by any bounded shift. -/
def ReadsAtScale (g : ChartGrid A) (Y : ℝ → X) (U : Set X) (z : A → ℕ → Z)
    (f : X → Z) (ε : ℝ) : Prop :=
  ∃ (B T : ℝ) (m : ℕ), ∀ i k, T ≤ g.time i → m ≤ k → g.Confined Y U i k →
    ∃ t : ℝ, |t - g.time (g.shift i k)| ≤ B ∧ dist (f (Y t)) (z i k) ≤ ε

variable {z : A → ℕ → Z} {f : X → Z} {ε : ℝ}

theorem ReadsAtScale.endpoint (hr : ReadsAtScale g Y U z f ε)
    (hs : StableOn Y G) {x : X} (hx : x ∈ G) (hf : ContinuousAt f x)
    {i : ℕ → A} {k : ℕ → ℕ} (he : AtEndpoint g Y U x i k) :
    ∃ w : ℕ → Z, Tendsto w atTop (𝓝 (f x)) ∧ ∀ᶠ j in atTop, dist (w j) (z (i j) (k j)) ≤ ε := by
  obtain ⟨B, T, m, hread⟩ := hr
  have hgood := he.stays.and ((he.late.eventually_ge_atTop T).and (he.long.eventually_ge_atTop m))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hgood
  choose! t ht using fun j (hj : N ≤ j) =>
    hread (i j) (k j) (hN j hj).2.1 (hN j hj).2.2 (hN j hj).1
  have hlim := hs (fun j => g.time (g.shift (i j) (k j))) t x hx he.time he.endpoint
    ⟨B, eventually_atTop.mpr ⟨N, fun j hj => (ht j hj).1⟩⟩
  exact ⟨f ∘ Y ∘ t, hf.tendsto.comp hlim, eventually_atTop.mpr ⟨N, fun j hj => (ht j hj).2⟩⟩

/-- One common finite accuracy suffices. No convergence of the original
discrete readout along the segment is assumed. -/
theorem ReadsAtScale.separates (hr : ReadsAtScale g Y U z f ε) (hs : StableOn Y G)
    {x y : X} (hx : x ∈ G) (hy : y ∈ G) (hf : ContinuousAt f x) (hf' : ContinuousAt f y)
    (hsep : ε + ε < dist (f x) (f y))
    {i i' : ℕ → A} {l k : ℕ → ℕ}
    (hl : AtEndpoint g Y U x i l) (hk : AtEndpoint g Y U y i' k) :
    ¬ Tendsto (fun j => dist (z (i j) (l j)) (z (i' j) (k j))) atTop (𝓝 0) := by
  intro h
  obtain ⟨u, hu, hu'⟩ := hr.endpoint hs hx hf hl
  obtain ⟨v, hv, hv'⟩ := hr.endpoint hs hy hf' hk
  have hle : dist (f x) (f y) ≤ ε + 0 + ε := by
    apply le_of_tendsto_of_tendsto (hu.dist hv)
      ((tendsto_const_nhds.add h).add tendsto_const_nhds)
    filter_upwards [hu', hv'] with j hj hj'
    rw [dist_comm] at hj'
    exact (dist_triangle4 (u j) (z (i j) (l j)) (z (i' j) (k j)) (v j)).trans
      (add_le_add (add_le_add hj le_rfl) hj')
  exact hsep.not_ge (by simpa using hle)

/-- A bounded-time shift, a local approximation accurate enough to
distinguish the two endpoint observations, and a finite-memory energy
with short paths imply the endpoint identity. -/
theorem endpoint_rigid_of_readouts {A Z : Type*} [MetricSpace Z] (hs : StableOn Y G)
    (hsep : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      ∃ (g : ChartGrid A) (z : A → ℕ → Z) (f : X → Z) (ε : ℝ)
        (d : PowerControl) (E : A → ℕ → ℝ),
        ContinuousAt f x ∧ ContinuousAt f y ∧ ε + ε < dist (f x) (f y) ∧
        ReadsAtScale g Y U z f ε ∧ HasPowerBudget g Y U d E z ∧ FiniteMemory g Y G U E) :
    EndpointRigid Y G U := by
  apply endpoint_rigid_of_memory (A := A) (Z := Z) hs
  intro x hx y hy hne
  obtain ⟨g, F, A, ε, d, E, hA, hA', hε, hr, hlen, hmem⟩ := hsep x hx y hy hne
  exact ⟨g, F, d, E, hlen, hmem,
    fun _ _ _ _ hl hk => hr.separates hs hx.1 hy.1 hA hA' hε hl hk⟩

end UniqueCFT.Selection
end
