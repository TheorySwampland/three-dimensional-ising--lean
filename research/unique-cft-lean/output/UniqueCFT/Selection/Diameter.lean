module

public import UniqueCFT.Selection.Chart
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith

/-! A uniform tube where one chart suffices for each late orbit segment.
The argument uses a first exit sampled at unit resolution. It requires no
continuity of the orbit at finite time. -/

@[expose] public section
namespace UniqueCFT.Selection

open Set Filter Metric
open scoped Topology

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}

/-- A limit along points approaching a nonempty closed set belongs to that set. -/
theorem mem_of_tendsto_infDist {u : ℕ → X} {x : X} (hg : IsClosed G) (hne : G.Nonempty)
    (hu : Tendsto u atTop (𝓝 x)) (hd : Tendsto (fun j => infDist (u j) G) atTop (𝓝 0)) :
    x ∈ G := by
  rw [hg.mem_iff_infDist_zero hne]
  exact tendsto_nhds_unique (((continuous_infDist_pt G).tendsto x).comp hu) hd

/-- Pick a unit interval bracketing the first departure from a ball.
If the starting observation is outside the ball we take both times equal to it. -/
private theorem bracket_exit {x : X} {a b r ε : ℝ} (hab : a ≤ b)
    (hsep : ε ≤ dist (Y a) (Y b)) (hr : r + r ≤ ε) :
    ∃ s t : ℝ, s ∈ Icc a b ∧ s ≤ t ∧ t ≤ s + 1 ∧ r ≤ dist (Y t) x ∧
      (dist (Y a) x < r → ∀ u ∈ Icc a s, dist (Y u) x < r) := by
  classical
  by_cases ha : dist (Y a) x < r
  · have hb : r ≤ dist (Y b) x := by
      have h := dist_triangle (Y a) x (Y b)
      rw [dist_comm x] at h
      linarith
    have H : ∃ n : ℕ, ∃ t ∈ Icc a b, t ≤ a + n ∧ r ≤ dist (Y t) x := by
      obtain ⟨n, hn⟩ := exists_nat_gt (b - a)
      exact ⟨n, b, ⟨hab, le_rfl⟩, by linarith, hb⟩
    let m := Nat.find H
    obtain ⟨t, ht, hle, hd⟩ := Nat.find_spec H
    have hm : 0 < m := by
      by_contra! hh
      have h0 : Nat.find H = 0 := Nat.eq_zero_of_le_zero hh
      rw [h0, Nat.cast_zero, add_zero] at hle
      exact ha.not_ge (show r ≤ dist (Y a) x from (le_antisymm hle ht.1) ▸ hd)
    let s := a + ((m - 1 : ℕ) : ℝ)
    have hstay (u : ℝ) (hu : u ∈ Icc a b) (hs : u ≤ s) : dist (Y u) x < r := by
      by_contra! h
      exact Nat.find_min H (show m - 1 < m by omega) ⟨u, hu, hs, h⟩
    have hst : s ≤ t := le_of_not_gt fun e => hd.not_gt (hstay t ht e.le)
    refine ⟨s, t, ⟨le_add_of_nonneg_right (Nat.cast_nonneg _), hst.trans ht.2⟩, hst,
      ?_, hd, fun _ u hu => hstay u ⟨hu.1, hu.2.trans (hst.trans ht.2)⟩ hu.2⟩
    have hs : s + 1 = a + (m : ℝ) := by
      rw [show s = a + ((m - 1 : ℕ) : ℝ) by rfl, add_assoc, ← Nat.cast_succ,
        show (m - 1).succ = m by omega]
    exact hs.symm ▸ hle
  · exact ⟨a, a, ⟨le_rfl, hab⟩, le_rfl, le_add_of_nonneg_right zero_le_one,
      le_of_not_gt ha, fun h => (ha h).elim⟩

/-- A sequence of late intervals staying in shrinking tubes cannot have
endpoints separated by a fixed positive distance. -/
private theorem no_separated_intervals (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty)
    {a b d : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (ha : Tendsto a atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) (hab : ∀ j, a j ≤ b j)
    (hclose : ∀ j, ∀ t ∈ Icc (a j) (b j), infDist (Y t) G < d j)
    (hsep : ∀ j, ε ≤ dist (Y (a j)) (Y (b j))) : False := by
  obtain ⟨k, x, hk, hx⟩ := hc a ha
  have hxG : x ∈ G := mem_of_tendsto_infDist hg hne hx
    (squeeze_zero' (Eventually.of_forall fun _ => infDist_nonneg)
      (Eventually.of_forall fun j => (hclose (k j) _ (left_mem_Icc.mpr (hab (k j)))).le)
      (hd.comp hk.tendsto_atTop))
  obtain ⟨R, hR, hrig⟩ := h.ball hxG
  let r := min R (ε / 2)
  have hr : 0 < r := lt_min hR (half_pos he)
  have hrε : r + r ≤ ε := by linarith [show r ≤ ε / 2 from min_le_right _ _]
  choose s t hseg hst hts hfar hstay using
    fun j => bracket_exit (x := x) (hab (k j)) (hsep (k j)) hrε
  have hs' : Tendsto s atTop atTop :=
    tendsto_atTop_mono (fun j => (hseg j).1) (ha.comp hk.tendsto_atTop)
  obtain ⟨l, y, hl, hy⟩ := hc s hs'
  have hyG : y ∈ G := mem_of_tendsto_infDist hg hne hy
    (squeeze_zero' (Eventually.of_forall fun _ => infDist_nonneg)
      (Eventually.of_forall fun j => (hclose _ _ (hseg (l j))).le)
      ((hd.comp hk.tendsto_atTop).comp hl.tendsto_atTop))
  have hty : Tendsto (Y ∘ t ∘ l) atTop (𝓝 y) := by
    refine hs (s ∘ l) (t ∘ l) y hyG (hs'.comp hl.tendsto_atTop) hy
      ⟨1, Eventually.of_forall fun j => ?_⟩
    simp only [Function.comp_apply]
    exact abs_le.mpr ⟨by linarith [hst (l j)], by linarith [hts (l j)]⟩
  have heq : x = y := by
    refine hrig (a ∘ k ∘ l) (s ∘ l) x y hxG hyG
      ((ha.comp hk.tendsto_atTop).comp hl.tendsto_atTop) ?_ (hx.comp hl.tendsto_atTop) hy
    filter_upwards [Metric.tendsto_nhds.mp (hx.comp hl.tendsto_atTop) r hr] with j hj
    exact ⟨(hseg (l j)).1, fun u hu =>
      (hstay (l j) hj u hu).trans_le (min_le_left _ _)⟩
  subst y
  obtain ⟨j, hj⟩ := (Metric.tendsto_nhds.mp hty r hr).exists
  exact (hfar (l j)).not_gt hj

/-- Local endpoint rigidity becomes uniform on late segments confined to
a sufficiently thin tube, independently of the duration of the segment. -/
theorem LocalRigidity.small_endpoints (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ᶠ a in atTop, ∀ b : ℝ, a ≤ b →
      (∀ t ∈ Icc a b, infDist (Y t) G < d) → dist (Y a) (Y b) < ε := by
  obtain ⟨d, _, hpos, hd⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  by_contra H
  have bad (n : ℕ) : ∃ a b : ℝ, (n : ℝ) ≤ a ∧ a ≤ b ∧
      (∀ t ∈ Icc a b, infDist (Y t) G < d n) ∧ ε ≤ dist (Y a) (Y b) := by
    by_contra! hn
    exact H ⟨d n, hpos n, eventually_atTop.mpr ⟨n, fun a ha b hab hnear =>
      hn a b ha hab hnear⟩⟩
  choose a b ha hab hclose hsep using bad
  exact no_separated_intervals h hc hs hg hne he (tendsto_atTop_mono ha
    tendsto_natCast_atTop_atTop) hd hab hclose hsep

/-- Any two observations on such a segment are close, with ordered or
unordered observation times. -/
theorem LocalRigidity.small_diameter (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ᶠ a in atTop, ∀ b : ℝ, (∀ t ∈ Icc a b, infDist (Y t) G < d) →
      ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, dist (Y u) (Y v) < ε := by
  obtain ⟨d, hd, hsmall⟩ := h.small_endpoints hc hs hg hne (half_pos he)
  refine ⟨d, hd, hsmall.mono fun a ha b hseg u hu v hv => ?_⟩
  have hleft (w) (hw : w ∈ Icc a b) : dist (Y a) (Y w) < ε / 2 :=
    ha w hw.1 fun t ht => hseg t ⟨ht.1, ht.2.trans hw.2⟩
  have hdist := dist_triangle (Y u) (Y a) (Y v)
  rw [dist_comm (Y u) (Y a)] at hdist
  linarith only [hdist, hleft u hu, hleft v hv]

/-- The image of a late interval in a fixed thin tube lies in one chart
from a finite family. The chart may depend on the interval. -/
theorem LocalRigidity.finite_charts (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsCompact G) (hne : G.Nonempty) :
    ∃ C : Set (Set X), C.Finite ∧ (∀ U ∈ C, IsOpen U ∧ EndpointRigid Y G U) ∧
      ∃ d > 0, ∀ᶠ a in atTop, ∀ b : ℝ, a ≤ b →
        (∀ t ∈ Icc a b, infDist (Y t) G < d) → ∃ U ∈ C, ∀ t ∈ Icc a b, Y t ∈ U := by
  let 𝒰 := {U : Set X | IsOpen U ∧ EndpointRigid Y G U}
  have cov : G ⊆ ⋃ U ∈ 𝒰, U := by
    intro x hx
    obtain ⟨r, hr, hrig⟩ := h.ball hx
    exact mem_iUnion₂.mpr ⟨Metric.ball x r, ⟨isOpen_ball, hrig⟩, mem_ball_self hr⟩
  obtain ⟨C, hsub, hf, hcov⟩ := hg.elim_finite_subcover_image (c := id)
    (fun _ (hU : _ ∈ 𝒰) => hU.1) cov
  have hcov' : G ⊆ ⋃₀ C := by rw [sUnion_eq_biUnion]; exact hcov
  obtain ⟨r, hr, hball⟩ := lebesgue_number_lemma_of_metric_sUnion hg
    (fun _ hU => (hsub hU).1) hcov'
  obtain ⟨d, hd, hsmall⟩ := h.small_endpoints hc hs hg.isClosed hne (half_pos hr)
  refine ⟨C, hf, fun _ hU => hsub hU, min d (r / 2), lt_min hd (half_pos hr), ?_⟩
  filter_upwards [hsmall] with a ha
  intro b hab hnear
  obtain ⟨x, hx, hxa⟩ := (infDist_lt_iff hne).mp
    (lt_min_iff.mp (hnear a (left_mem_Icc.mpr hab))).2
  obtain ⟨U, hU, hxU⟩ := hball x hx
  refine ⟨U, hU, fun t ht => hxU (mem_ball.mpr ?_)⟩
  have hta := ha t ht.1 fun s hs' =>
    (lt_min_iff.mp (hnear s ⟨hs'.1, hs'.2.trans ht.2⟩)).1
  rw [dist_comm] at hta
  linarith only [dist_triangle (Y t) (Y a) x, hta, hxa]

/-- On the fixed tube the endpoint identity holds without specifying a chart. -/
theorem LocalRigidity.tube (h : LocalRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsCompact G) (hne : G.Nonempty) :
    ∃ d > 0, EndpointRigid Y G {x | infDist x G < d} := by
  obtain ⟨C, hf, hrig, d, hd, hseg⟩ := h.finite_charts hc hs hg hne
  refine ⟨d, hd, ?_⟩
  intro a b x y hx hy ha hstay hx' hy'
  have hev : ∀ᶠ j in atTop, ∃ U ∈ C, a j ≤ b j ∧ ∀ t ∈ Icc (a j) (b j), Y t ∈ U := by
    filter_upwards [ha.eventually hseg, hstay] with j hj hj'
    obtain ⟨U, hU, hU'⟩ := hj (b j) hj'.1 hj'.2
    exact ⟨U, hU, hj'.1, hU'⟩
  obtain ⟨U, hU, hv⟩ := (frequently_exists_finite hf).mp hev.frequently
  obtain ⟨k, hk, hk'⟩ := exists_seq_forall_of_frequently hv
  exact (hrig U hU).2 (a ∘ k) (b ∘ k) x y hx hy (ha.comp hk) (Eventually.of_forall hk')
    (hx'.comp hk) (hy'.comp hk)

end UniqueCFT.Selection
