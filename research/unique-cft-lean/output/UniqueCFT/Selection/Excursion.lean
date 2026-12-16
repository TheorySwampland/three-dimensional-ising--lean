module

public import UniqueCFT.Selection.Window
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! Recurrence and loss of a bounded potential.
A gain at each marked time forces arbitrarily late drops inside gaps between
marks. The single-sided slope estimate places a quiet window near each end
of such a drop. This is the discrete argument in the last part of closure.md. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter
open scoped Topology

/-- The potential need only have a finite upper bound along some cofinal
sequence of times, which can depend on the table. -/
def CofinalBound (M : ℕ → ℝ) : Prop :=
  ∃ B : ℝ, ∃ᶠ n in atTop, M n ≤ B

/-- Positive gains are measured at marked times. -/
structure VisitBounds (V : ℕ → Prop) (M : ℕ → ℝ) (T : ℕ) (δ : ℝ) : Prop where
  bounded : CofinalBound M
  gain : ∀ n, T ≤ n → V n → M n + δ ≤ M (n + 1)

/-- Two separated centers and their quiet windows lie in a common unmarked
interval. The left margin accommodates the threshold in the slope bound. -/
structure WindowPair (V : ℕ → Prop) (M : ℕ → ℝ) (T L : ℕ) (e : ℝ) (p q : ℕ) : Prop where
  late : T + 2 * L ≤ p
  separated : p + 2 * L < q
  clear : ∀ n, p ≤ n + 2 * L → n ≤ q + 2 * L → ¬ V n
  left : Quiet M p (2 * L) (6 * (L : ℝ) * e)
  right : Quiet M q (2 * L) (6 * (L : ℝ) * e)

variable {V : ℕ → Prop} {δ : ℝ}

section Single

variable {M : ℕ → ℝ} {T L : ℕ} {e : ℝ}

/-- If visits recur, at least half a gain is lost before or at the next
visit on arbitrarily late gaps. An upper bound on just a cofinal set of
observations is enough, even if all those observations are unmarked. -/
theorem VisitBounds.exists_drop (h : VisitBounds V M T δ)
    (hv : ∃ᶠ n in atTop, V n) (hδ : 0 < δ) (N : ℕ) :
    ∃ i j : ℕ, max N T ≤ i ∧ i < j ∧ V i ∧
      (∀ n, i < n → n < j → ¬ V n) ∧ δ / 2 ≤ M (i + 1) - M j := by
  classical
  by_contra hbad
  -- Without a drop after the most recent mark, each later value exceeds
  -- the starting value by half a gain.
  have rise (i : ℕ) (hi : max N T ≤ i) (hvi : V i) (j : ℕ) (hj : i < j) :
      M i + δ / 2 < M j := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      let marks := (Finset.Ico i j).filter V
      have hm : marks.Nonempty := ⟨i, Finset.mem_filter.mpr
        ⟨Finset.mem_Ico.mpr ⟨le_rfl, hj⟩, hvi⟩⟩
      let m := marks.max' hm
      obtain ⟨hmij, hvm⟩ := Finset.mem_filter.mp (marks.max'_mem hm)
      obtain ⟨him, hmj⟩ := Finset.mem_Ico.mp hmij
      have prev : M i ≤ M m := by
        rcases him.eq_or_lt with h' | h'
        · exact le_of_eq (congrArg M h')
        · exact (le_add_of_nonneg_right (half_pos hδ).le).trans (ih m hmj h').le
      have hgap : ∀ n, m < n → n < j → ¬ V n := by
        intro n hmn hnj hvn
        exact hmn.not_ge (Finset.le_max' marks n (Finset.mem_filter.mpr
          ⟨Finset.mem_Ico.mpr ⟨him.trans hmn.le, hnj⟩, hvn⟩))
      have hsmall : M (m + 1) - M j < δ / 2 :=
        lt_of_not_ge fun hd => hbad ⟨m, j, hi.trans him, hmj, hvm, hgap, hd⟩
      linarith only [hsmall, prev, h.gain m ((le_max_right N T).trans (hi.trans him)) hvm]
  let S := {x : ℝ | ∃ n, max N T ≤ n ∧ V n ∧ M n = x}
  obtain ⟨n, hn, hvn⟩ := frequently_atTop.mp hv (max N T)
  have hne : S.Nonempty := ⟨M n, n, hn, hvn, rfl⟩
  have hbd : BddAbove S := by
    obtain ⟨B, hB⟩ := h.bounded
    refine ⟨B, ?_⟩
    rintro _ ⟨m, hm, hvm, rfl⟩
    obtain ⟨j, hj, hjB⟩ := frequently_atTop'.mp hB m
    exact (le_add_of_nonneg_right (half_pos hδ).le).trans ((rise m hm hvm j hj).le.trans hjB)
  obtain ⟨_, ⟨i, hi, hvi, rfl⟩, hnear⟩ := exists_lt_of_lt_csSup hne
    (sub_lt_self _ (half_pos hδ))
  obtain ⟨j, hj, hvj⟩ := frequently_atTop'.mp hv i
  have hj' : M j ≤ sSup S := le_csSup hbd ⟨j, hi.trans hj.le, hvj, rfl⟩
  linarith only [hj', hnear, rise i hi hvi j hj]

/-- A single table forces descent between two late, quiet centers whenever
marked times are unbounded and the accumulated error is sufficiently small. -/
theorem VisitBounds.exists_window_pair (h : VisitBounds V M T δ)
    (hv : ∃ᶠ n in atTop, V n) (hδ : 0 < δ) (hs : LowerSlope M T e)
    (he : 0 ≤ e) (hL : 0 < L) (herr : 32 * (L : ℝ) * e < δ) (N : ℕ) :
    ∃ p q : ℕ, N ≤ p ∧ WindowPair V M T L e p q ∧ δ / 4 ≤ M p - M q := by
  obtain ⟨i, j, hi, hij, _, hgap, hdrop⟩ := h.exists_drop hv hδ N
  obtain ⟨p, q, hp, hpq, hq, hl, hr, hdiff⟩ :=
    exists_quiet_pair hs he (a := i + 1) (by omega) hij hdrop hL herr
  refine ⟨p, q, by omega, ⟨by omega, hpq, ?_, hl, hr⟩, hdiff⟩
  exact fun n hn hn' => hgap n (by omega) (by omega)

end Single

/-- Endpoint comparison on shrinking-error tables. It suffices to obtain
one subsequence with vanishing difference for each late pair of sequences.
No absolute limiting value and no uniform bound over tables is required. -/
def NoPersistentDrop (V : ℕ → Prop) (M : ℕ → ℕ → ℝ) (T L : ℕ → ℕ) (e : ℕ → ℝ) : Prop :=
  ∀ p q : ℕ → ℕ, Tendsto p atTop atTop →
    (∀ᶠ k in atTop, WindowPair V (M k) (T k) (L k) (e k) (p k) (q k)) →
    ∃ s : ℕ → ℕ, Tendsto s atTop atTop ∧
      Tendsto (fun k => M (s k) (p (s k)) - M (s k) (q (s k))) atTop (𝓝 0)

/-- A uniform positive gain and endpoint comparison rule out recurrent
visits. The potential bound and the time threshold may vary with the table. -/
theorem eventually_no_visits {M : ℕ → ℕ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}
    (hδ : 0 < δ)
    (hb : ∀ᶠ k in atTop, VisitBounds V (M k) (T k) δ)
    (hs : ∀ᶠ k in atTop, LowerSlope (M k) (T k) (e k))
    (he : ∀ᶠ k in atTop, 0 ≤ e k) (hL : ∀ᶠ k in atTop, 0 < L k)
    (herr : Tendsto (fun k => (L k : ℝ) * e k) atTop (𝓝 0))
    (hc : NoPersistentDrop V M T L e) :
    ∀ᶠ n in atTop, ¬ V n := by
  apply not_frequently.mp
  intro hv
  have hselect : ∀ᶠ k in atTop, ∃ p q, k ≤ p ∧
      WindowPair V (M k) (T k) (L k) (e k) p q ∧ δ / 4 ≤ M k p - M k q := by
    have hsmall : ∀ᶠ k in atTop, (L k : ℝ) * e k < δ / 32 :=
      herr.eventually (gt_mem_nhds (by linarith))
    filter_upwards [hb, hs, he, hL, hsmall] with k hb' hs' he' hL' hsmall'
    exact hb'.exists_window_pair hv hδ hs' he' hL' (by linarith only [hsmall']) k
  obtain ⟨N, hN⟩ := eventually_atTop.mp hselect
  choose! p q hpq using hN
  have hp : Tendsto p atTop atTop := tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨N, fun k hk => (hpq k hk).1⟩) tendsto_id
  obtain ⟨s, hs', hd⟩ := hc p q hp
    (eventually_atTop.mpr ⟨N, fun k hk => (hpq k hk).2.1⟩)
  have hlt := hd.eventually (gt_mem_nhds (show 0 < δ / 4 by linarith))
  obtain ⟨k, hk, hlt'⟩ := ((hs'.eventually (eventually_ge_atTop N)).and hlt).exists
  exact (hpq (s k) hk).2.2.not_gt hlt'

end UniqueCFT.Selection
