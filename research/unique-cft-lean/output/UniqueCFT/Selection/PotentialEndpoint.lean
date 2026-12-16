module

public import UniqueCFT.Selection.Chart
public import UniqueCFT.Selection.Potential

/-! From real-time endpoint limits to the exclusion of recurrent visits.
The endpoint value uses only the limiting state. It is evaluated on quiet
windows, with no continuity required of this value on the set of states. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- Along any quiet sequence converging in state space, the limiting state
lies in G and the potential tends to the value associated to that state. -/
def EndpointIdentification (Y : ℝ → X) (G : Set X) (M : ℕ → ℝ → ℝ)
    (T L : ℕ → ℕ) (c : X → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k → QuietSequence M T L k t →
    Tendsto (Y ∘ t) atTop (𝓝 x) →
      x ∈ G ∧ Tendsto (fun j => M (k j) (t j)) atTop (𝓝 (c x))

variable {Y : ℝ → X} {G : Set X} {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ}
  {e : ℕ → ℝ} {c : X → ℝ} {V : ℕ → Prop}

/-- Recognition of the limiting state does not require an absolute
potential value. -/
def RecognizesEndpoints (Y : ℝ → X) (G : Set X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k → QuietSequence M T L k t →
    Tendsto (Y ∘ t) atTop (𝓝 x) → x ∈ G

/-- Two observations in the same sequence of tables that converge to
the same state have vanishing difference. A common, possibly unbounded
additive constant in each table cancels. -/
def EndpointDifference (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) : Prop :=
  ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
    QuietSequence M T L k t → QuietSequence M T L k u →
    Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
    Tendsto (fun j => M (k j) (t j) - M (k j) (u j)) atTop (𝓝 0)

/-- Absolute endpoint limits imply the relative test on the same tables. -/
theorem EndpointIdentification.difference (hid : EndpointIdentification Y G M T L c) :
    EndpointDifference Y M T L := by
  intro k t u x hk ht hu hx hy
  simpa only [sub_self] using (hid k t x hk ht hx).2.sub (hid k u x hk hu hy).2

/-- Compactness ensures a common subsequence of the two endpoints.
Rigidity identifies their states, so the sampled potential difference
must vanish along that subsequence. -/
theorem EndpointDifference.no_persistent_drop (hd : EndpointDifference Y M T L)
    (hstate : RecognizesEndpoints Y G M T L)
    (h : PotentialControl M T L e) (hcompact : CompactTail Y) (hst : StableOn Y G)
    (hrigid : UnmarkedRigid Y G V) :
    NoPersistentDrop V (fun k => sample (M k)) T L e := by
  intro p q hp hw
  have hpq : ∀ᶠ k in atTop, p k ≤ q k :=
    hw.mono fun k hk => (Nat.le_add_right _ _).trans hk.separated.le
  have hq := tendsto_atTop_mono' atTop hpq hp
  obtain ⟨t, htp, ht, ht'⟩ := h.select_times hp (hw.mono fun _ w => ⟨w.late, w.left⟩)
  obtain ⟨u, huq, hu, hu'⟩ := h.select_times hq ((hw.and hpq).mono
    fun _ w => ⟨w.1.late.trans w.2, w.1.right⟩)
  obtain ⟨i, x, hi, hx⟩ := hcompact t ht.time
  obtain ⟨j, y, hj, hy⟩ := hcompact (u ∘ i) (hu.time.comp hi.tendsto_atTop)
  let k := i ∘ j
  have hk : StrictMono k := hi.comp hj
  have hkt := hk.tendsto_atTop
  have htx : Tendsto (Y ∘ t ∘ k) atTop (𝓝 x) := hx.comp hj.tendsto_atTop
  have hxG := hstate k (t ∘ k) x hk (ht.comp hkt) htx
  have hyG := hstate k (u ∘ k) y hk (hu.comp hkt) hy
  have hpx := hst.back_unit (p := p ∘ k) (s := t ∘ k) (hp.comp hkt) (hkt.eventually htp) hxG htx
  have hqy := hst.back_unit (p := q ∘ k) (s := u ∘ k) (hq.comp hkt) (hkt.eventually huq) hyG hy
  have heq : x = y := by
    refine hrigid (p ∘ k) (q ∘ k) x y hxG hyG (hp.comp hk.tendsto_atTop) ?_ hpx hqy
    exact (hk.tendsto_atTop.eventually (hw.and hpq)).mono fun _ w => ⟨w.2, fun n hn hn' =>
      w.1.clear n (hn.trans (Nat.le_add_right _ _)) (hn'.trans (Nat.le_add_right _ _))⟩
  subst y
  refine ⟨k, hkt, ?_⟩
  have hdiff := hd k (t ∘ k) (u ∘ k) x hk (ht.comp hkt) (hu.comp hkt) htx hy
  have hp' : Tendsto (fun i => M i (p i) - M i (t i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, ← Real.dist_eq, dist_comm] using ht'
  have hq' : Tendsto (fun i => M i (u i) - M i (q i)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [Real.norm_eq_abs, ← Real.dist_eq] using hu'
  simpa only [Function.comp_apply, sub_add_sub_cancel, zero_add, sample] using
    ((hp'.comp hkt).add hdiff).add (hq'.comp hkt)

/-- A fixed positive derivative on an initial fraction of each marked
unit interval precludes infinitely many visits. Each table needs its own
tail bound, with no common bound over the whole family. -/
theorem eventually_no_visits_of_difference (hd : EndpointDifference Y M T L)
    (hstate : RecognizesEndpoints Y G M T L)
    (h : PotentialControl M T L e) (hcompact : CompactTail Y) (hst : StableOn Y G)
    (hrigid : UnmarkedRigid Y G V)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hg : ∀ᶠ k in atTop, ∀ n : ℕ, T k ≤ n → V n →
      ∀ t ∈ Ioo (n : ℝ) (n + τ), δ ≤ deriv (M k) t) :
    ∀ᶠ n in atTop, ¬ V n := by
  have hgpos : 0 < δ * τ / 2 := half_pos (mul_pos hδ hτ)
  refine eventually_no_visits hgpos ?_ (h.slope.mono fun _ hs => hs.sample_lower)
    h.nonneg h.pos h.small (hd.no_persistent_drop hstate h hcompact hst hrigid)
  filter_upwards [h.slope, h.nonneg, hb, hg, h.tendsto_loss.eventually (gt_mem_nhds hgpos)]
    with k hs he hbound hgain hloss
  exact hs.visit_bounds he hτ.le hτ' hloss.le hbound hgain

/-- Absolute endpoint identification gives a useful special case. -/
theorem eventually_no_visits_of_cofinal_bound (hid : EndpointIdentification Y G M T L c)
    (h : PotentialControl M T L e) (hcompact : CompactTail Y) (hst : StableOn Y G)
    (hrigid : UnmarkedRigid Y G V)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hg : ∀ᶠ k in atTop, ∀ n : ℕ, T k ≤ n → V n →
      ∀ t ∈ Ioo (n : ℝ) (n + τ), δ ≤ deriv (M k) t) :
    ∀ᶠ n in atTop, ¬ V n := by
  exact eventually_no_visits_of_difference hid.difference
    (fun k t x hk ht hx => (hid k t x hk ht hx).1) h hcompact hst hrigid hb hδ hτ hτ' hg

/-- The same criterion with a pointwise upper bound on the tail of each
table, as supplied by the original differential estimate. -/
theorem eventually_no_visits_of_endpoint (hid : EndpointIdentification Y G M T L c)
    (h : PotentialControl M T L e) (hcompact : CompactTail Y) (hst : StableOn Y G)
    (hrigid : UnmarkedRigid Y G V)
    (hb : ∀ᶠ k in atTop, ∃ B : ℝ, ∀ t : ℝ, (T k : ℝ) ≤ t → M k t ≤ B)
    {δ τ : ℝ} (hδ : 0 < δ) (hτ : 0 < τ) (hτ' : τ ≤ 1)
    (hg : ∀ᶠ k in atTop, ∀ n : ℕ, T k ≤ n → V n →
      ∀ t ∈ Ioo (n : ℝ) (n + τ), δ ≤ deriv (M k) t) :
    ∀ᶠ n in atTop, ¬ V n := by
  refine eventually_no_visits_of_cofinal_bound hid h hcompact hst hrigid ?_ hδ hτ hτ' hg
  filter_upwards [hb] with k hk
  obtain ⟨B, hB⟩ := hk
  exact ⟨B, ((eventually_ge_atTop (T k)).mono fun n hn => hB n (Nat.cast_le.mpr hn)).frequently⟩

end UniqueCFT.Selection
end
