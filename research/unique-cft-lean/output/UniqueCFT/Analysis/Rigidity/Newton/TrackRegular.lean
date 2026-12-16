module

public import UniqueCFT.Analysis.Rigidity.Newton.TrackControl
public import UniqueCFT.Analysis.Rigidity.Newton.TrackRecenter
import Mathlib.Tactic.Linarith

/-! Regularity of all the target angles at one observed parameter,
with one common radius and Lipschitz constant across finitely many
sectors. The original tracks and comparison functions are retained. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Newton

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E} {v : (E × ℝ) × ℝ → ℝ} {B : Finset (Track E)} {A : Set E} {K : ℝ}

theorem Targets.of_control (p : Targets v a (-1) 1) (hb : p.B ⊆ B)
    (hk : 3 ≤ K) (h : Controlled B a K) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), Regular p.B a r K := by
  obtain ⟨d,hd,hi⟩ := p.inside
  obtain ⟨t,ht,hh⟩ := Metric.eventually_nhds_iff_ball.mp h
  rw [← ball_prod_same] at hh
  filter_upwards [show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds,
    (eventually_le_nhds hd).filter_mono nhdsWithin_le_nhds] with r hr hu hr'
  have he {y : E} {x : ℝ} (hy : y ∈ ball a r) (hx : x ∈ Ioc (0:ℝ) r) :
      (y,x) ∈ ball (a,(0:ℝ)) t := by
    rw [← ball_prod_same]
    refine ⟨ball_subset_ball hu.le hy,?_⟩
    change x ∈ ball (0:ℝ) t
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hx.1]
    exact hx.2.trans_lt hu
  refine ⟨hr,by linarith only [hk],p.left,p.right,?_,?_,?_⟩
  · exact fun b hm y hy x hx => hi y (ball_subset_ball hr' hy) x (Ioc_subset_Ioc_right hr' hx) b hm
  · intro b hm c hn y hy z hz x hx s hs
    exact (@hh ((y,x),(z,s)) ⟨he hy hx,he hz hs⟩ hx.1 hs.1 b (hb hm)).2 c (hb hn)
  intro b hm y hy z hz x hx s hs
  exact (@hh ((y,x),(z,s)) ⟨he hy hx,he hz hs⟩ hx.1 hs.1 b (hb hm)).1

variable [CompleteSpace E]

theorem Targets.regular (p : Targets v a (-1) 1) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ r K : ℝ, Regular p.B y r K := by
  apply ((controlled_near p.B p.branch ha hd).and_eventually p.recenter).mono
  rintro y ⟨⟨hy,K,hK,hh⟩,q,hq⟩
  obtain ⟨r,hr⟩ := (q.of_control hq.subset hK hh).exists
  exact ⟨hy,r,K,hq ▸ hr⟩

theorem Targets.simultaneous {ι : Type*} [Fintype ι] {f : ι → (E × ℝ) × ℝ → ℝ}
    (p : ∀ i, Targets (f i) a (-1) 1) (ha : a ∈ A)
    (hd : ∀ᶠ y in 𝓝 a, y ∈ A → Detects A y) :
    ∃ᶠ y in 𝓝 a, y ∈ A ∧ ∃ r K : ℝ, ∀ i, ∃ q : Targets (f i) y (-1) 1,
      q.B = (p i).B ∧ Regular q.B y r K := by
  let B := Finset.univ.biUnion fun i => (p i).B
  have hB (i : ι) : (p i).B ⊆ B := fun _ h => Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩
  have hb : ∀ b ∈ B, Branch b a := by
    intro b h
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp h
    exact (p i).branch b hi
  have hg : ∀ᶠ y in 𝓝 a, ∀ i, ∃ q : Targets (f i) y (-1) 1, q.B = (p i).B :=
    eventually_all.mpr fun i => (p i).recenter
  apply ((controlled_near B hb ha hd).and_eventually hg).mono
  rintro y ⟨⟨hy,K,hK,hh⟩,hp⟩
  have ht : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, ∃ q : Targets (f i) y (-1) 1,
      q.B = (p i).B ∧ Regular q.B y r K := by
    refine eventually_all.mpr fun i => ?_
    obtain ⟨q,hq⟩ := hp i
    exact (q.of_control (hq.subset.trans (hB i)) hK hh).mono fun _ hr => ⟨q,hq,hr⟩
  obtain ⟨r,hr⟩ := ht.exists
  exact ⟨hy,r,K,hr⟩

end UniqueCFT.Rigidity.Newton
end
