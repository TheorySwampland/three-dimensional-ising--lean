module

public import UniqueCFT.Selection.LandingCrossing
public import UniqueCFT.Selection.PotentialEquality
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! The range of the potential on equality states. Recurrent gains of
size δ force a whole closed interval of length δ / 2 in the range.
Only differences at quiet observations on common tables must have limits. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}
  {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ} {c : X → ℝ}

/-- Compare two quiet observations even when their limiting states are
different. This condition allows an arbitrary additive constant per table. -/
def RelativeValue (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) (c : X → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x y : X), StrictMono k →
    QuietSequence M T L k t → QuietSequence M T L k u →
    Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 y) →
      Tendsto (fun j => M (k j) (t j) - M (k j) (u j)) atTop (𝓝 (c x - c y))

theorem EndpointValue.relative (h : EndpointValue Y M T L c) :
    RelativeValue Y M T L c :=
  fun k t u x y hk ht hu hx hy => (h k t x hk ht hx).sub (h k u y hk hu hy)

theorem RelativeValue.difference (h : RelativeValue Y M T L c) :
    EndpointDifference Y M T L := by
  intro k t u x hk ht hu hx hy
  simpa only [sub_self] using h k t u x x hk ht hu hx hy

/-- A fixed-depth descent places an interval of that length in the range.
For each intermediate depth the second subsequence is chosen separately. -/
theorem PotentialControl.interval_of_drop (h : PotentialControl M T L e) (hc : CompactTail Y)
    (hr : RecognizesEndpoints Y G M T L) (hv : RelativeValue Y M T L c)
    {a b : ℕ → ℕ} {d : ℝ} (hd : 0 < d) (ha : Tendsto a atTop atTop)
    (hdrop : ∀ᶠ k in atTop, T k ≤ a k ∧ a k ≤ b k ∧ d ≤ M k (a k) - M k (b k)) :
    ∃ x ∈ G, Icc (c x - d) (c x) ⊆ c '' G := by
  obtain ⟨t, ht, hzero⟩ := h.at_depth hd ha hdrop (left_mem_Icc.mpr hd.le)
  obtain ⟨i, x, hi, hx⟩ := hc t ht.time
  refine ⟨x, hr i (t ∘ i) x hi (ht.comp hi.tendsto_atTop) hx, ?_⟩
  intro r hr'
  have hdepth : c x - r ∈ Icc 0 d :=
    ⟨sub_nonneg.mpr hr'.2, by linarith only [hr'.1]⟩
  obtain ⟨u, hu, hlim⟩ := h.at_depth hd ha hdrop hdepth
  obtain ⟨j, y, hj, hy⟩ := hc (u ∘ i) (hu.time.comp hi.tendsto_atTop)
  let k := i ∘ j
  have hk : StrictMono k := hi.comp hj
  have hkt := hk.tendsto_atTop
  refine ⟨y, hr k (u ∘ k) y hk (hu.comp hkt) hy, ?_⟩
  have hdif := hv k (t ∘ k) (u ∘ k) x y hk (ht.comp hkt) (hu.comp hkt)
    (hx.comp hj.tendsto_atTop) hy
  have hlim' : Tendsto (fun j => M (k j) (t (k j)) - M (k j) (u (k j)))
      atTop (𝓝 (c x - r)) := by
    simpa only [Function.comp_def, sub_sub_sub_cancel_left, sub_zero]
      using (hlim.sub hzero).comp hkt
  exact sub_right_inj.mp (tendsto_nhds_unique hdif hlim')

/-- Recurrent gains and a cofinal upper bound supply the descent. The
times of the gains may depend arbitrarily on the table. -/
theorem late_drop_of_gains (T : ℕ → ℕ)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ᶠ k in atTop, ∃ᶠ n : ℕ in atTop, sample (M k) n + δ ≤ sample (M k) (n + 1)) :
    ∃ a b : ℕ → ℕ, Tendsto a atTop atTop ∧
      ∀ᶠ k in atTop, T k ≤ a k ∧ a k ≤ b k ∧ δ / 2 ≤ M k (a k) - M k (b k) := by
  have hsel : ∀ᶠ k in atTop, ∃ a b : ℕ, k ≤ a ∧ T k ≤ a ∧ a ≤ b ∧
      δ / 2 ≤ M k a - M k b := by
    filter_upwards [hg, hb] with k hgain hbound
    have hvis : VisitBounds (fun n => sample (M k) n + δ ≤ sample (M k) (n + 1))
        (sample (M k)) (T k) δ := ⟨hbound, fun _ _ h' => h'⟩
    obtain ⟨i, j, hi, hij, _, _, hfall⟩ := hvis.exists_drop hgain hδ k
    exact ⟨i + 1, j, by omega, by omega, hij, hfall⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsel
  choose! a b hab using hN
  have hp := eventually_atTop.mpr ⟨N, hab⟩
  have ha : Tendsto a atTop atTop := tendsto_atTop_mono' _ (hp.mono fun _ hk => hk.1) tendsto_id
  exact ⟨a, b, ha, hp.mono fun _ hk => hk.2⟩

/-- A gain δ occurring arbitrarily late in each table forces a whole
closed interval of length δ / 2 in the range of the equality values. -/
theorem PotentialControl.interval_of_gains (h : PotentialControl M T L e) (hc : CompactTail Y)
    (hr : RecognizesEndpoints Y G M T L) (hv : RelativeValue Y M T L c)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ᶠ k in atTop, ∃ᶠ n : ℕ in atTop, sample (M k) n + δ ≤ sample (M k) (n + 1)) :
    ∃ x ∈ G, Icc (c x - δ / 2) (c x) ⊆ c '' G := by
  obtain ⟨_, _, ha, hd⟩ := late_drop_of_gains T hb hδ hg
  exact h.interval_of_drop hc hr hv (half_pos hδ) ha hd

end UniqueCFT.Selection
end
