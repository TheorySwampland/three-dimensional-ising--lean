module

public import UniqueCFT.Selection.Hereditary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A late discrete path close to the stable set has small diameter.
Apply relative rigidity at just one accumulation point of the whole
family of paths, and use its first exit in either direction. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G : Set X} {x : X}

theorem exit_right {p q : ℕ} {r : ℝ} (hpq : p ≤ q)
    (hp : dist (Y p) x < r) (hq : r ≤ dist (Y q) x) :
    ∃ m, p ≤ m ∧ m < q ∧ r ≤ dist (Y (m+1:ℕ)) x ∧
      ∀ i, p ≤ i → i ≤ m → dist (Y (i:ℕ)) x < r := by
  have h : ∃ i : ℕ, p ≤ i ∧ r ≤ dist (Y i) x := ⟨q,hpq,hq⟩
  obtain ⟨h₁,h₂⟩ := Nat.find_spec h
  have h₃ := Nat.find_min' h ⟨hpq,hq⟩
  have h₄ : p < Nat.find h := h₁.lt_of_ne fun he => hp.not_ge (he.symm ▸ h₂)
  refine ⟨Nat.find h - 1,by omega,by omega,?_,fun i hi hm => ?_⟩
  · rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  exact lt_of_not_ge fun he => Nat.find_min h (by omega : i < Nat.find h) ⟨hi,he⟩

theorem exit_left {p q : ℕ} {r : ℝ} (hpq : p ≤ q)
    (hp : r ≤ dist (Y p) x) (hq : dist (Y q) x < r) :
    ∃ m, p ≤ m ∧ m < q ∧ r ≤ dist (Y (m:ℕ)) x ∧
      ∀ i, m+1 ≤ i → i ≤ q → dist (Y (i:ℕ)) x < r := by
  let S := (Finset.Icc p q).filter fun i : ℕ => r ≤ dist (Y i) x
  have hh : S.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl,hpq⟩,hp⟩⟩
  obtain ⟨hi,hr⟩ := Finset.mem_filter.mp (S.max'_mem hh)
  obtain ⟨hpm,hmq⟩ := Finset.mem_Icc.mp hi
  refine ⟨_,hpm,hmq.lt_of_ne (fun he => hq.not_ge (he ▸ hr)),hr,?_⟩
  intro i hu hv
  apply lt_of_not_ge
  intro he
  exact (show S.max' hh < i from hu).not_ge
    (Finset.le_max' S i (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,hv⟩,he⟩))

theorem exit_from_middle {a b p : ℕ} {r ε : ℝ} (hp : p ∈ Icc a b)
    (hab : ε ≤ dist (Y a) (Y b)) (hr : r + r ≤ ε) :
    ∃ m t : ℕ, m ∈ Icc a b ∧ |(t:ℝ) - m| ≤ 1 ∧ r ≤ dist (Y t) x ∧
      (dist (Y p) x < r → ∀ i, min p m ≤ i → i ≤ max p m → dist (Y (i:ℕ)) x < r) := by
  by_cases h : dist (Y p) x < r
  · by_cases hb : r ≤ dist (Y b) x
    · obtain ⟨m,hm,ht,hf,hs⟩ := exit_right hp.2 h hb
      exact ⟨m,m+1,⟨hp.1.trans hm,ht.le⟩,by simp,hf,fun _ => by
        rw [min_eq_left hm,max_eq_right hm]; exact hs⟩
    have ha : r ≤ dist (Y a) x := by
      have hd := dist_triangle (Y a) x (Y b)
      rw [dist_comm x] at hd
      linarith
    obtain ⟨m,hm,ht,hf,hs⟩ := exit_left hp.1 ha h
    refine ⟨m+1,m,⟨by omega,(show m+1 ≤ p from ht).trans hp.2⟩,?_,hf,fun _ => ?_⟩
    · push_cast
      rw [show (m:ℝ) - (m+1) = -1 by ring]
      norm_num
    rw [min_eq_right (show m+1 ≤ p from ht),max_eq_left (show m+1 ≤ p from ht)]
    exact hs
  exact ⟨p,p,hp,by simp,le_of_not_gt h,fun h' => (h h').elim⟩

namespace HereditaryRigidity

theorem no_separated (h : HereditaryRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty)
    {a b : ℕ → ℕ} {d : ℕ → ℝ} {ε : ℝ} (he : 0 < ε) (ha : Tendsto a atTop atTop)
    (hd : Tendsto d atTop (𝓝 0)) (hab : ∀ j, a j ≤ b j)
    (hclose : ∀ j, ∀ m ∈ Icc (a j) (b j), infDist (Y (m:ℕ)) G < d j)
    (hsep : ∀ j, ε ≤ dist (Y (a j)) (Y (b j))) : False := by
  let A := {z | ∃ k p : ℕ → ℕ, Tendsto k atTop atTop ∧
    (∀ j, p j ∈ Icc (a (k j)) (b (k j))) ∧ Tendsto (fun j => Y (p j)) atTop (𝓝 z)}
  have hA : A ⊆ G := by
    rintro z ⟨k,p,hk,hp,hz⟩
    exact mem_of_tendsto_infDist hg hne hz (squeeze_zero (fun _ => infDist_nonneg)
      (fun j => (hclose _ _ (hp j)).le) (hd.comp hk))
  have hA' : A.Nonempty := by
    obtain ⟨k,x,hk,hx⟩ := hc (fun j => a j) (tendsto_natCast_atTop_atTop.comp ha)
    exact ⟨x,k,a ∘ k,hk.tendsto_atTop,fun j => ⟨le_rfl,hab _⟩,hx⟩
  obtain ⟨x,hx,R,hR,hrig⟩ := h.discrete hs hA hA'
  obtain ⟨k,p,hk,hp,hx'⟩ := hx
  have hx : x ∈ A := ⟨k,p,hk,hp,hx'⟩
  let r := min R (ε/2)
  have hr : 0 < r := lt_min hR (half_pos he)
  have hrε : r + r ≤ ε := by linarith only [show r ≤ ε/2 from min_le_right _ _]
  choose m t hm hd' ht hh using fun j =>
    exit_from_middle (x := x) (hp j) (hsep (k j)) hrε
  have hp' : Tendsto p atTop atTop := tendsto_atTop_mono (fun j => (hp j).1) (ha.comp hk)
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun j => (hm j).1) (ha.comp hk)
  obtain ⟨l,y,hl,hy⟩ := hc (fun j => m j) (tendsto_natCast_atTop_atTop.comp hm')
  have yl : y ∈ A := ⟨k ∘ l,m ∘ l,hk.comp hl.tendsto_atTop,fun j => hm (l j),hy⟩
  have hy' : Tendsto (fun j => Y (t (l j))) atTop (𝓝 y) :=
    hs (fun j => m (l j)) (fun j => t (l j)) y (hA yl)
      (tendsto_natCast_atTop_atTop.comp (hm'.comp hl.tendsto_atTop)) hy
      ⟨1,.of_forall fun j => hd' (l j)⟩
  have heq : x = y := by
    refine hrig.either hx yl (hp'.comp hl.tendsto_atTop) (hm'.comp hl.tendsto_atTop)
      ?_ (hx'.comp hl.tendsto_atTop) hy
    filter_upwards [Metric.tendsto_nhds.mp (hx'.comp hl.tendsto_atTop) r hr]
      with j hj n hn hn'
    exact ((hh (l j) hj n hn hn').trans_le (min_le_left _ _)).not_ge
  subst y
  obtain ⟨j,hj⟩ := (Metric.tendsto_nhds.mp hy' r hr).exists
  exact (ht (l j)).not_gt hj

theorem small_endpoints (h : HereditaryRigidity Y G) (hc : CompactTail Y)
    (hs : StableOn Y G) (hg : IsClosed G) (hne : G.Nonempty) {ε : ℝ} (he : 0 < ε) :
    ∃ d > 0, ∀ᶠ a : ℕ in atTop, ∀ b : ℕ, a ≤ b →
      (∀ n ∈ Icc a b, infDist (Y (n:ℕ)) G < d) → dist (Y a) (Y b) < ε := by
  obtain ⟨d,_,hp,hd⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  by_contra H
  have bad (j : ℕ) : ∃ a b : ℕ, j ≤ a ∧ a ≤ b ∧
      (∀ n ∈ Icc a b, infDist (Y (n:ℕ)) G < d j) ∧ ε ≤ dist (Y a) (Y b) := by
    by_contra! h'
    exact H ⟨d j,hp j,eventually_atTop.mpr ⟨j,fun a ha b hb hh => h' a b ha hb hh⟩⟩
  choose a b ha hab hs' he' using bad
  exact h.no_separated hc hs hg hne he (tendsto_atTop_mono ha tendsto_id) hd hab hs' he'

end HereditaryRigidity
end UniqueCFT.Selection
