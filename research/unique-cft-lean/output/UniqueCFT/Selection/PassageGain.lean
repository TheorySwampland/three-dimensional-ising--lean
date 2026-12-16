module

public import UniqueCFT.Selection.HereditaryPath
public import UniqueCFT.Selection.LandingInterval
import Mathlib.Tactic.Linarith

/-! Any fixed separation in observation space forces a fixed positive
sample increment somewhere in the intervening half-open interval.
Thus the cost of leaving a neighborhood can be compared with the
loss inside it without knowing a rate for the diameter estimate. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

def PassageGain (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T : ℕ → ℕ) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ k in atTop,
    ∀ a b : ℕ, T k ≤ a → a ≤ b → ε ≤ dist (Y a) (Y b) →
      ∃ n : ℕ, a ≤ n ∧ n < b ∧ sample (M k) n + δ ≤ sample (M k) (n+1)

theorem StableOn.small_step (hs : StableOn Y G) (hc : CompactTail Y)
    (hg : IsClosed G) (hne : G.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ᶠ n : ℕ in atTop, infDist (Y n) G < d → dist (Y n) (Y (n+1:ℕ)) < ε := by
  obtain ⟨d,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  by_contra H
  have hb (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ infDist (Y n) G < d j ∧ ε ≤ dist (Y n) (Y (n+1:ℕ)) := by
    by_contra! h
    exact H ⟨d j,hp j,eventually_atTop.mpr ⟨j,fun n hn hh => h n hn hh⟩⟩
  choose n hn hm hf using hb
  have ht := tendsto_atTop_mono hn tendsto_id
  obtain ⟨k,x,hk,hx⟩ := hc (fun j => n j) (tendsto_natCast_atTop_atTop.comp ht)
  have hxG := mem_of_tendsto_infDist hg hne hx
    (squeeze_zero (fun _ => infDist_nonneg) (fun j => (hm (k j)).le) (hd.comp hk.tendsto_atTop))
  have hh := hs.forward_unit (p := n ∘ k) (s := fun j => (n (k j)+1:ℕ))
    (ht.comp hk.tendsto_atTop) (.of_forall fun _ => by simp) hxG hx
  have hle := ge_of_tendsto (hx.dist hh) (.of_forall fun j => hf (k j))
  rw [dist_self] at hle
  exact he.not_ge hle

theorem HereditaryRigidity.exit (h : HereditaryRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, a ≤ b → ε ≤ dist (Y a) (Y b) →
      ∃ n : ℕ, a ≤ n ∧ n < b ∧ d ≤ infDist (Y n) G := by
  obtain ⟨d,hd,hu⟩ := h.small_endpoints hc hs hg hne (half_pos he)
  obtain ⟨e,he',hv⟩ := hs.small_step hc hg hne (half_pos he)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hv
  refine ⟨min d e,lt_min hd he',?_⟩
  filter_upwards [hu,eventually_ge_atTop N] with a ha ha' b hab hsep
  have hlt : a < b := hab.lt_of_ne fun h => by rw [h,dist_self] at hsep; exact he.not_ge hsep
  by_contra! hbad
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  have hs' := ha m (by omega) (fun n hn =>
    (hbad n hn.1 (by have := hn.2; omega)).trans_le (min_le_left _ _))
  have ht' := hN m (by omega) ((hbad m (by omega) (by omega)).trans_le (min_le_right _ _))
  exact hsep.not_gt ((dist_triangle _ _ _).trans_lt ((add_lt_add hs' ht').trans_eq (add_halves ε)))

theorem PotentialControl.passage (h : PotentialControl M T L e) (hT : Tendsto T atTop atTop)
    (hc : CompactTail Y) (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty)
    (hsub : equalitySet Y M T ⊆ G) (hr : HereditaryRigidity Y G) : PassageGain Y M T := by
  intro ε hε
  obtain ⟨d,hd,he⟩ := hr.exit hc hs hg hne hε
  obtain ⟨δ,hδ,hgain⟩ := h.exists_gain hT hc hs hsub hd
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine ⟨δ,hδ,?_⟩
  filter_upwards [h.slope,hgain,hT.eventually (eventually_ge_atTop N)]
    with k hk hg' hn a b ha hab hsep
  obtain ⟨n,hn',hnb,hx⟩ := hN a (hn.trans ha) b hab hsep
  have hh := hk.growth (Nat.cast_le.mpr (ha.trans hn'))
    (le_add_of_nonneg_right zero_le_one) (hg' n (ha.trans hn') hx)
  refine ⟨n,hn',hnb,?_⟩
  simp only [sample,Nat.cast_add,Nat.cast_one]
  linarith only [hh]

end UniqueCFT.Selection
