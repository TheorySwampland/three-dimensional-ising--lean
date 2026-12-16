module

public import UniqueCFT.Selection.ChartObservation
public import UniqueCFT.Selection.ChartPower
import Mathlib.Tactic.Linarith

/-! Energy comparison without a limiting coding map. Finite restart estimates
are needed only for the scalar energy of each readout. Comparing the last
two consecutive layers gives vanishing gain, hence vanishing energy. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Metric Set
open scoped Topology BigOperators

variable {X A Z : Type*} [MetricSpace X] [MetricSpace Z]
variable {Y : ℝ → X} {G U : Set X} {g : ChartGrid A}

/-- A long calculation can be restarted at a fixed distance from its end
with arbitrary prescribed accuracy. The finite computation has a limit at
the relevant stable state. The depth and limiting value may vary with accuracy. -/
def FiniteMemory (g : ChartGrid A) (Y : ℝ → X) (G U : Set X) (f : A → ℕ → Z) : Prop :=
  ∀ x ∈ G ∩ closure U, ∀ ε > (0 : ℝ), ∃ (h : ℕ) (z : Z) (T : ℝ),
    (∀ i : ℕ → A, Tendsto (g.time ∘ i) atTop atTop →
      Tendsto (Y ∘ g.time ∘ i) atTop (𝓝 x) → (∀ᶠ j in atTop, g.Confined Y U (i j) h) →
      Tendsto (fun j => f (i j) h) atTop (𝓝 z)) ∧
    ∀ i k, T ≤ g.time i → h ≤ k → g.Confined Y U i k →
      dist (f i k) (f (g.shift i (k - h)) h) ≤ ε

/-- Endpoint comparisons require just a single common restart depth for
the two sequences at each accuracy. -/
theorem FiniteMemory.endpoint_comparison {f : A → ℕ → Z} (hm : FiniteMemory g Y G U f)
    (hs : StableOn Y G) {x : X} (hx : x ∈ G) {i i' : ℕ → A} {k k' : ℕ → ℕ}
    (h : AtEndpoint g Y U x i k) (h' : AtEndpoint g Y U x i' k') :
    Tendsto (fun j => dist (f (i j) (k j)) (f (i' j) (k' j))) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have hp : 0 < ε / 5 := by linarith
  obtain ⟨l, z, T, hf, hmem⟩ := hm x ⟨hx, h.mem_closure⟩ _ hp
  have hclose (i : ℕ → A) (k : ℕ → ℕ) (hd : AtEndpoint g Y U x i k) :
      ∀ᶠ j in atTop, dist (f (i j) (k j)) z < ε / 2 := by
    let a := fun j => g.shift (i j) (k j - l)
    have htrim := hd.trim hs hx l
    have hlim := hf a htrim.time htrim.endpoint
      ((hd.stays.and (hd.long.eventually_ge_atTop l)).mono fun _ hj =>
        g.confined_suffix hj.1 hj.2)
    filter_upwards [Metric.tendsto_nhds.mp hlim _ hp, hd.late.eventually_ge_atTop T,
      hd.long.eventually_ge_atTop l, hd.stays] with j hj hj₁ hj₂ hj₃
    have hle : dist (f (i j) (k j)) (f (a j) l) ≤ ε / 5 := hmem _ _ hj₁ hj₂ hj₃
    linarith only [he, hj, hle, dist_triangle (f (i j) (k j)) (f (a j) l) z]
  filter_upwards [hclose i k h, hclose i' k' h'] with j hj hj'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
  rw [dist_comm] at hj'
  linarith only [hj, hj', dist_triangle (f (i j) (k j)) z (f (i' j) (k' j))]

/-- Local power bounds, allowing a loss on each step whose accumulated
absolute value is controlled uniformly in the length of the segment. -/
def HasPowerBudget (g : ChartGrid A) (Y : ℝ → X) (U : Set X)
    (d : PowerControl) (E : A → ℕ → ℝ) (f : A → ℕ → Z) : Prop :=
  ∃ (loss : ℝ → ℝ) (T : ℝ) (m : ℕ), Tendsto loss atTop (𝓝 0) ∧
    ∀ (i : A) (l k : ℕ), T ≤ g.time i → m ≤ l → l ≤ k → g.Confined Y U i k →
      ∃ v r : ℕ → ℝ, d.Segment (f i) (E i) v r l k ∧
        ∑ n ∈ Finset.Ico l k, |r n| ≤ loss (g.time i)

namespace HasPowerBudget

variable {E : A → ℕ → ℝ} {d : PowerControl} {f : A → ℕ → Z}

/-- No equation on a limiting code is needed. On the last step of a
long stable segment the variation of energy tends to zero by memory. -/
theorem endpoint_zero (h : HasPowerBudget g Y U d E f) (hs : StableOn Y G)
    (hm : FiniteMemory g Y G U E) {x : X} (hx : x ∈ G) {i : ℕ → A} {k : ℕ → ℕ}
    (he : AtEndpoint g Y U x i k) :
    Tendsto (fun j => E (i j) (k j)) atTop (𝓝 0) := by
  obtain ⟨_, T, m, _, hseg⟩ := h
  have hdist := hm.endpoint_comparison hs hx he (he.trim hs hx 1)
  apply d.terminal_zero (u := fun j => E (i j) (k j - 1))
  · filter_upwards [he.stays, he.late.eventually_ge_atTop T,
      he.long.eventually_ge_atTop (m + 1)] with j hj hT hmk
    obtain ⟨v, _, hlen, _⟩ := hseg (i j) (k j - 1) (k j) hT (by omega) (by omega) hj
    have hstep := (hlen (k j - 1) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)).1
    rw [Nat.sub_add_cancel (show 1 ≤ k j by omega)] at hstep
    exact ⟨_, hstep⟩
  · simpa only [tendsto_iff_dist_tendsto_zero, Real.dist_eq, sub_zero, dist_zero_right,
      Real.norm_eq_abs, abs_abs] using hdist

/-- Pairing two long prefixes of one chart gives agreement of their
observations whenever the energy has finite memory at both ends. -/
theorem readout_close (h : HasPowerBudget g Y U d E f) (hs : StableOn Y G)
    (hm : FiniteMemory g Y G U E) {x y : X} (hx : x ∈ G) (hy : y ∈ G)
    {i : ℕ → A} {l k : ℕ → ℕ} (hlk : ∀ᶠ j in atTop, l j ≤ k j)
    (hl : AtEndpoint g Y U x i l) (hk : AtEndpoint g Y U y i k) :
    Tendsto (fun j => dist (f (i j) (l j)) (f (i j) (k j))) atTop (𝓝 0) := by
  have hpc := d.continuous_primitive.tendsto 0
  have hleft := hpc.comp (h.endpoint_zero hs hm hx hl)
  have hright := hpc.comp (h.endpoint_zero hs hm hy hk)
  obtain ⟨loss, T, m, hloss, hseg⟩ := h
  have hbound := (hright.sub hleft).add (hloss.comp hk.late)
  rw [sub_self, add_zero] at hbound
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ hbound
  filter_upwards [hk.stays, hk.late.eventually_ge_atTop T,
    hl.long.eventually_ge_atTop m, hlk] with j hj ht hm' hle
  obtain ⟨v, r, hlen, hr⟩ := hseg (i j) _ _ ht hm' hle hj
  exact ((dist_le_Ico_sum_dist (f (i j)) hle).trans (d.path_length hle hlen)).trans
    (add_le_add_right hr _)

end HasPowerBudget

/-- Scalar or metric observations may use different energy functions,
step sizes, restart depths and error budgets for each pair of limiting states. -/
theorem endpoint_rigid_of_memory {A Z : Type*} [MetricSpace Z] (hs : StableOn Y G)
    (hsep : ∀ x ∈ G ∩ closure U, ∀ y ∈ G ∩ closure U, x ≠ y →
      ∃ (g : ChartGrid A) (f : A → ℕ → Z) (d : PowerControl) (E : A → ℕ → ℝ),
        HasPowerBudget g Y U d E f ∧ FiniteMemory g Y G U E ∧
        ∀ (i : ℕ → A) (l k : ℕ → ℕ), (∀ j, l j ≤ k j) →
          AtEndpoint g Y U x i l → AtEndpoint g Y U y i k →
          ¬ Tendsto (fun j => dist (f (i j) (l j)) (f (i j) (k j))) atTop (𝓝 0)) :
    EndpointRigid Y G U := by
  intro a b x y hx hy ha hab hx' hy'
  by_contra hne
  have hlong := hs.long_of_ne hx ha (hab.mono fun _ h => h.1) hx' hy' hne
  have hxU : x ∈ G ∩ closure U := ⟨hx, isClosed_closure.mem_of_tendsto hx'
    (hab.mono fun _ hj => subset_closure (hj.2 _ (left_mem_Icc.mpr hj.1)))⟩
  have hyU : y ∈ G ∩ closure U := ⟨hy, isClosed_closure.mem_of_tendsto hy'
    (hab.mono fun _ hj => subset_closure (hj.2 _ (right_mem_Icc.mpr hj.1)))⟩
  obtain ⟨g, f, d, E, hlen, hmem, hne'⟩ := hsep x hxU y hyU hne
  obtain ⟨i, k, hle, hleft, hright⟩ := g.select_endpoints hs hx hy ha hlong
    (hab.mono fun _ h => h.2) hx' hy'
  exact hne' i id k hle hleft hright
    (hlen.readout_close hs hmem hx hy (Eventually.of_forall hle) hleft hright)

end UniqueCFT.Selection
end
