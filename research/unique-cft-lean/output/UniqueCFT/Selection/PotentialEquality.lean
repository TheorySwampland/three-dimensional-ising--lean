module

public import UniqueCFT.Selection.PotentialEndpoint
public import UniqueCFT.Selection.Landing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! The set of states selected by a disappearing potential derivative.
A bound along arbitrarily late observations gives nonemptiness. Sequential
compactness and stability then force a uniform gain at every marked visit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology

variable {X : Type*} [MetricSpace X]

/-- Limit states at which a sequence of increasingly fine tables realizes
zero derivative in the limit. Only observations after each threshold count. -/
def equalitySet (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T : ℕ → ℕ) : Set X :=
  {x | ∃ (k : ℕ → ℕ) (t : ℕ → ℝ), Tendsto k atTop atTop ∧ Tendsto t atTop atTop ∧
    (∀ᶠ j in atTop, (T (k j) : ℝ) ≤ t j) ∧
    Tendsto (fun j => deriv (M (k j)) (t j)) atTop (𝓝 0) ∧ Tendsto (Y ∘ t) atTop (𝓝 x)}

variable {Y : ℝ → X} {G : Set X} {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ}
  {e : ℕ → ℝ} {x : X}

/-- No state is added beyond the actual cluster set. -/
theorem equalitySet_subset_clusterSet : equalitySet Y M T ⊆ clusterSet Y := by
  rintro _ ⟨_, t, _, ht, _, _, hx⟩
  exact ⟨t, ht, hx⟩

/-- Simultaneous threshold and tolerance form of the sequence definition. -/
theorem mem_equalitySet_iff :
    x ∈ equalitySet Y M T ↔ ∀ N : ℕ, ∀ ε : ℝ, 0 < ε →
      ∃ (k : ℕ) (t : ℝ), N ≤ k ∧ (N : ℝ) ≤ t ∧ (T k : ℝ) ≤ t ∧
        |deriv (M k) t| < ε ∧ dist (Y t) x < ε := by
  constructor
  · rintro ⟨k, t, hk, ht, hlate, hd, hx⟩ N ε hε
    have h₁ := hk.eventually (eventually_ge_atTop N)
    have h₂ := ht.eventually (eventually_ge_atTop (N : ℝ))
    have h₃ := Metric.tendsto_nhds.mp hd ε hε
    have h₄ := Metric.tendsto_nhds.mp hx ε hε
    obtain ⟨j, hj, hj', hj'', hjd, hjx⟩ :=
      (h₁.and (h₂.and (hlate.and (h₃.and h₄)))).exists
    exact ⟨k j, t j, hj, hj', hj'', by simpa only [Real.dist_eq, sub_zero] using hjd, hjx⟩
  · intro h
    obtain ⟨ε, _, hpos, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
    choose k t hk ht hl hd hx using fun j => h j (ε j) (hpos j)
    refine ⟨k, t, tendsto_atTop_mono hk tendsto_id,
      tendsto_atTop_mono ht tendsto_natCast_atTop_atTop, Eventually.of_forall hl, ?_, ?_⟩
    · refine Metric.tendsto_nhds.mpr fun δ hδ => ?_
      filter_upwards [hz.eventually (gt_mem_nhds hδ)] with j hj
      simpa only [Real.dist_eq, sub_zero] using (hd j).trans hj
    · exact Metric.tendsto_nhds.mpr fun δ hδ =>
        (hz.eventually (gt_mem_nhds hδ)).mono fun j hj => (hx j).trans hj

/-- The set of equality states is closed, with no continuity assumption on
the orbit or on how the potentials depend on the table index. -/
theorem isClosed_equalitySet : IsClosed (equalitySet Y M T) := by
  apply closure_subset_iff_isClosed.mp
  intro x hx
  refine mem_equalitySet_iff.mpr fun N ε hε => ?_
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ε / 2) (half_pos hε)
  obtain ⟨k, t, hk, ht, hT, hd, hty⟩ := mem_equalitySet_iff.mp hy N (ε / 2) (half_pos hε)
  refine ⟨k, t, hk, ht, hT, hd.trans (half_lt_self hε), ?_⟩
  rw [dist_comm] at hxy
  linarith only [dist_triangle (Y t) y x, hxy, hty]

/-- A potential bounded above at arbitrarily late integer times cannot have
derivative bounded away from zero from below on a tail. -/
theorem SlopeControl.exists_small_deriv {m : ℝ → ℝ} {a : ℕ} {r : ℝ}
    (h : SlopeControl m a r) (hb : CofinalBound (sample m))
    {ε : ℝ} (hε : 0 < ε) (N : ℝ) :
    ∃ t : ℝ, N ≤ t ∧ (a : ℝ) ≤ t ∧ deriv m t < ε := by
  by_contra! hbad
  obtain ⟨B, hB⟩ := hb
  let s := max N (a : ℝ)
  have hlate := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    ((eventually_ge_atTop s).and (eventually_gt_atTop (s + (B - m s) / ε)))
  obtain ⟨n, hn, hn', hn''⟩ := (hB.and_eventually hlate).exists
  have hlow := h.growth (a := s) (le_max_right _ _) hn' (c := ε)
    (fun t ht => hbad t ((le_max_left _ _).trans ht.1.le) ((le_max_right _ _).trans ht.1.le))
  have hhigh : B - m s < ((n : ℝ) - s) * ε :=
    (div_lt_iff₀ hε).mp (lt_sub_iff_add_lt'.mpr hn'')
  change m n ≤ B at hn
  linarith only [hlow, hhigh, hn]

/-- A diverging sequence of late times with asymptotically nonpositive
derivative has derivative tending to zero. -/
theorem PotentialControl.tendsto_deriv (h : PotentialControl M T L e)
    {k : ℕ → ℕ} {t ε : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    (hlate : ∀ᶠ j in atTop, (T (k j) : ℝ) ≤ t j) (hz : Tendsto ε atTop (𝓝 0))
    (hsmall : ∀ᶠ j in atTop, deriv (M (k j)) (t j) ≤ ε j) :
    Tendsto (fun j => deriv (M (k j)) (t j)) atTop (𝓝 0) := by
  have hneg : Tendsto (fun j => -e (k j)) atTop (𝓝 0) := by
    simpa only [neg_zero, Function.comp_apply] using (h.tendsto_loss.comp hk).neg
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hz
    (((hk.eventually h.slope).and hlate).mono fun _ hj => hj.1.lower _ hj.2) hsmall

/-- Arbitrarily late finite upper observations on each sufficiently fine
table are enough for the existence of an equality state. -/
theorem PotentialControl.equalitySet_nonempty (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k))) :
    (equalitySet Y M T).Nonempty := by
  obtain ⟨ε, _, hpos, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (h.slope.and hb)
  choose! t ht using fun j hj =>
    (hN j hj).1.exists_small_deriv (hN j hj).2 (hpos j) (j : ℝ)
  have ht' : Tendsto t atTop atTop :=
    tendsto_atTop_mono' _ (eventually_atTop.mpr ⟨N, fun j hj => (ht j hj).1⟩)
      tendsto_natCast_atTop_atTop
  have hlate : ∀ᶠ j in atTop, (T j : ℝ) ≤ t j :=
    eventually_atTop.mpr ⟨N, fun j hj => (ht j hj).2.1⟩
  have hd : Tendsto (fun j => deriv (M j) (t j)) atTop (𝓝 0) :=
    h.tendsto_deriv (k := id) tendsto_id hlate hz
      (eventually_atTop.mpr ⟨N, fun j hj => (ht j hj).2.2.le⟩)
  obtain ⟨k, x, hk, hx⟩ := hc t ht'
  have hkt := hk.tendsto_atTop
  exact ⟨x, k, t ∘ k, hkt, ht'.comp hkt, hkt.eventually hlate, hd.comp hkt, hx⟩

/-- If G contains all equality states, each late marked unit interval
has derivative uniformly positive throughout its interior. A shift back
from a hypothetical small-derivative time uses stability at its limit. -/
theorem PotentialControl.exists_gain (h : PotentialControl M T L e)
    (hT : Tendsto T atTop atTop) (hc : CompactTail Y) (hs : StableOn Y G)
    (hsub : equalitySet Y M T ⊆ G) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, ∀ᶠ k in atTop, ∀ n : ℕ, T k ≤ n → d ≤ infDist (Y n) G →
      ∀ t ∈ Ioo (n : ℝ) (n + 1), δ ≤ deriv (M k) t := by
  by_contra hbad
  obtain ⟨ε, _, hpos, hz⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have hsel (j : ℕ) : ∃ (k n : ℕ) (t : ℝ), j ≤ k ∧ T k ≤ n ∧
      d ≤ infDist (Y n) G ∧ t ∈ Ioo (n : ℝ) (n + 1) ∧ deriv (M k) t < ε j := by
    by_contra hnone
    refine hbad ⟨ε j, hpos j, eventually_atTop.mpr ⟨j, ?_⟩⟩
    intro k hk n hn hn' t ht
    exact le_of_not_gt fun hlt => hnone ⟨k, n, t, hk, hn, hn', ht, hlt⟩
  choose k n t hk hn hmark hnt hsmall using hsel
  have hk' := tendsto_atTop_mono hk tendsto_id
  have hn' := tendsto_atTop_mono hn (hT.comp hk')
  have ht : Tendsto t atTop atTop := tendsto_atTop_mono (fun j => (hnt j).1.le)
    (tendsto_natCast_atTop_atTop.comp hn')
  have hlate : ∀ᶠ j in atTop, (T (k j) : ℝ) ≤ t j :=
    Eventually.of_forall fun j => (Nat.cast_le.mpr (hn j)).trans (hnt j).1.le
  have hderiv := h.tendsto_deriv hk' hlate hz (Eventually.of_forall fun j => (hsmall j).le)
  obtain ⟨i, x, hi, hx⟩ := hc t ht
  have hi' := hi.tendsto_atTop
  have hxG : x ∈ G := hsub ⟨k ∘ i, t ∘ i, hk'.comp hi', ht.comp hi',
    hi'.eventually hlate, hderiv.comp hi', hx⟩
  have hback := hs.back_unit (p := n ∘ i) (s := t ∘ i) (hn'.comp hi')
    (Eventually.of_forall fun j => Ioo_subset_Icc_self (hnt (i j))) hxG hx
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hback d hd).exists
  exact hj.not_ge ((hmark (i j)).trans (infDist_le_dist_of_mem hxG))

/-- Real-time convergence from the equality states. Each table is only
bounded along a cofinal set. A single bounded time shift suffices for the
uniform gain, and rigidity is imposed locally at equality states. -/
theorem PotentialControl.tendsto_of_endpoint (h : PotentialControl M T L e)
    (hT : Tendsto T atTop atTop) (hc : CompactTail Y)
    (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hl : LocalRigidity Y (equalitySet Y M T))
    {c : X → ℝ} (hid : EndpointIdentification Y (equalitySet Y M T) M T L c) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  refine hl.tendsto_of_no_visits hc hs isClosed_equalitySet (h.equalitySet_nonempty hc hb)
    equalitySet_subset_clusterSet ?_
  intro d hd hrigid
  obtain ⟨δ, hδ, hg⟩ := h.exists_gain hT hc hs (Subset.refl _) hd
  exact eventually_no_visits_of_cofinal_bound hid h hc hs hrigid hb hδ zero_lt_one le_rfl hg

/-- The scalar comparison at the selected real observation times.
The endpoint need not be assigned a value along arbitrary approaches. -/
def EndpointValue (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) (c : X → ℝ) : Prop :=
  ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k → QuietSequence M T L k t →
    Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (fun j => M (k j) (t j)) atTop (𝓝 (c x))

/-- The vanishing derivative already identifies the limiting state as
an equality state, independently of the potential value itself. -/
theorem recognizes_equality_set :
    RecognizesEndpoints Y (equalitySet Y M T) M T L := by
  intro k t x hk ht hx
  refine ⟨k, t, hk.tendsto_atTop, ht.time, ?_, ht.small, hx⟩
  exact ht.late.mono fun j hj => le_trans (le_add_of_nonneg_right
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg (L (k j))))) hj

/-- Absolute values and vanishing derivatives together identify the endpoint. -/
theorem EndpointValue.identifies {c : X → ℝ} (h : EndpointValue Y M T L c) :
    EndpointIdentification Y (equalitySet Y M T) M T L c :=
  fun k t x hk ht hx => ⟨recognizes_equality_set k t x hk ht hx, h k t x hk ht hx⟩

/-- Starting the estimates later preserves the one-sided control. -/
theorem PotentialControl.raise (h : PotentialControl M T L e)
    {S : ℕ → ℕ} (hTS : ∀ k, T k ≤ S k) : PotentialControl M S L e := by
  refine ⟨?_, h.nonneg, h.pos, h.small⟩
  filter_upwards [h.slope] with k hk
  have hle : (T k : ℝ) ≤ S k := Nat.cast_le.mpr (hTS k)
  exact ⟨fun t ht => hk.diff t (hle.trans ht), fun t ht => hk.lower t (hle.trans ht)⟩

/-- An endpoint observed after the raised thresholds also satisfies
the original thresholds. -/
theorem QuietSequence.lower {S k : ℕ → ℕ} {t : ℕ → ℝ} (h : QuietSequence M S L k t)
    (hTS : ∀ j, T j ≤ S j) : QuietSequence M T L k t := by
  refine ⟨h.time, ?_, h.small, h.flat⟩
  exact h.late.mono fun j hj => le_trans
    (add_le_add_left (Nat.cast_le.mpr (hTS (k j))) _) hj

/-- The endpoint criterion needs no growth assumption on the thresholds.
The auxiliary larger thresholds are used only to obtain the uniform gain. -/
theorem PotentialControl.tendsto_of_differences (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hl : LocalRigidity Y (equalitySet Y M T))
    (hv : EndpointDifference Y M T L) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  let S := fun k => max (T k) k
  have hTS : ∀ k, T k ≤ S k := fun _ => le_max_left _ _
  have hS : Tendsto S atTop atTop := tendsto_atTop_mono (fun _ => le_max_right _ _) tendsto_id
  have hsub : equalitySet Y M S ⊆ equalitySet Y M T := by
    rintro x ⟨k, t, hk, ht, hlate, hd, hx⟩
    exact ⟨k, t, hk, ht, hlate.mono fun j hj => (Nat.cast_le.mpr (hTS (k j))).trans hj, hd, hx⟩
  refine hl.tendsto_of_no_visits hc hs isClosed_equalitySet (h.equalitySet_nonempty hc hb)
    equalitySet_subset_clusterSet ?_
  intro d hd hrigid
  obtain ⟨δ, hδ, hg⟩ := (h.raise hTS).exists_gain hS hc hs hsub hd
  have hv' : EndpointDifference Y M S L :=
    fun k t u x hk ht hu hx hy => hv k t u x hk (ht.lower hTS) (hu.lower hTS) hx hy
  exact eventually_no_visits_of_difference hv'
    (fun k t x hk ht hx => hsub (recognizes_equality_set k t x hk ht hx))
    (h.raise hTS) hc hs hrigid hb hδ zero_lt_one le_rfl hg

/-- Absolute endpoint values give the convergence criterion as a special case. -/
theorem PotentialControl.tendsto_of_values (h : PotentialControl M T L e)
    (hc : CompactTail Y) (hb : ∀ᶠ k in atTop, CofinalBound (sample (M k)))
    (hs : StableOn Y (equalitySet Y M T))
    (hl : LocalRigidity Y (equalitySet Y M T))
    {c : X → ℝ} (hv : EndpointValue Y M T L c) :
    ∃ x ∈ equalitySet Y M T, Tendsto Y atTop (𝓝 x) := by
  exact h.tendsto_of_differences hc hb hs hl hv.identifies.difference

end UniqueCFT.Selection
end
