module

public import UniqueCFT.Selection.Descent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Choose

/-! A recurrent fall has two distinct limiting states. Both observations
can be chosen near the extreme values of the selected subinterval,
with all the original times still in the prescribed region. -/

@[expose] public section
namespace UniqueCFT.Selection

open Filter Set Metric
open scoped Topology Classical

variable {X : Type*} [MetricSpace X] {Y : ℝ → X} {G U : Set X}
    {M : ℕ → ℝ → ℝ} {T L : ℕ → ℕ} {e : ℕ → ℝ}

def RepeatedDrop (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T : ℕ → ℕ) (U : Set X) : Prop :=
  ∃ d > (0:ℝ), ∃ᶠ k in atTop, ∃ a b : ℕ, T k ≤ a ∧ a ≤ b ∧
    d ≤ sample (M k) a - sample (M k) b ∧ ∀ n ∈ Icc a b, Y (n:ℕ) ∈ U

def descentSet (Y : ℝ → X) (G : Set X) (M : ℕ → ℝ → ℝ) (T : ℕ → ℕ) :=
  {x | x ∈ G ∧ ∀ r > (0:ℝ), RepeatedDrop Y M T (ball x r)}

structure DescentPath (Y : ℝ → X) (M : ℕ → ℝ → ℝ) (T L : ℕ → ℕ) (e : ℕ → ℝ)
    (U : Set X) (x y : X) where
  k : ℕ → ℕ
  p : ℕ → ℕ
  q : ℕ → ℕ
  d : ℝ
  late : Tendsto k atTop atTop
  time : Tendsto p atTop atTop
  left : Tendsto (fun j => Y (p j)) atTop (𝓝 x)
  right : Tendsto (fun j => Y (q j)) atTop (𝓝 y)
  inside : ∀ᶠ j in atTop,
    Descent (sample (M (k j))) (T (k j)) (L (k j)) (e (k j)) d (p j) (q j) ∧
      ∀ n ∈ Icc (p j) (q j), Y (n:ℕ) ∈ U

theorem RepeatedDrop.path (h : RepeatedDrop Y M T U)
    (hp : PotentialControl M T L e) (hT : Tendsto T atTop atTop) (hc : CompactTail Y)
    (hs : StableOn Y G) (hr : RecognizesEndpoints Y G M T L)
    (hv : EndpointDifference Y M T L) :
    ∃ x ∈ G, ∃ y ∈ G, x ≠ y ∧ Nonempty (DescentPath Y M T L e U x y) := by
  obtain ⟨d,hd,h⟩ := h
  obtain ⟨k,hk,hh⟩ := extraction_of_frequently_atTop h
  choose a b ha hab hfall hu using hh
  have hc' := hp.subsequence hk.tendsto_atTop
  obtain ⟨p,q,hpq⟩ := hc'.descent (a := a) (b := b) hd
    (.of_forall fun j => ⟨ha j,hab j,hfall j⟩)
  have htime := tendsto_atTop_mono ha (hT.comp hk.tendsto_atTop)
  have hpt := tendsto_atTop_mono' atTop (hpq.mono fun _ hj => hj.1) htime
  have hqt := tendsto_atTop_mono' atTop (hpq.mono fun _ hj => hj.2.2.order) hpt
  obtain ⟨t,ht,ht',htp⟩ := hc'.select_times hpt
    (hpq.mono fun _ hj => ⟨hj.2.2.late,hj.2.2.left⟩)
  obtain ⟨u,hu',hu'',huq⟩ := hc'.select_times hqt
    (hpq.mono fun _ hj => ⟨hj.2.2.late.trans hj.2.2.order,hj.2.2.right⟩)
  obtain ⟨i,x,hi,hx⟩ := hc t ht'.time
  obtain ⟨m,y,hm,hy⟩ := hc (u ∘ i) (hu''.time.comp hi.tendsto_atTop)
  let l := i ∘ m
  have hl : StrictMono l := hi.comp hm
  have hlt := hl.tendsto_atTop
  have hx' : Tendsto (Y ∘ t ∘ l) atTop (𝓝 x) := hx.comp hm.tendsto_atTop
  have htx := ht'.unindex.comp hlt
  have huy := hu''.unindex.comp hlt
  have hxG := hr _ _ _ (hk.comp hl) htx hx'
  have hyG := hr _ _ _ (hk.comp hl) huy hy
  have hpl := hpt.comp hlt
  have hql := hqt.comp hlt
  refine ⟨x,hxG,y,hyG,?_,⟨⟨k ∘ l,p ∘ l,q ∘ l,d/2,hk.tendsto_atTop.comp hlt,hpl,
    hs.back_unit hpl (hlt.eventually ht) hxG hx',
    hs.back_unit hql (hlt.eventually hu') hyG hy,?_⟩⟩⟩
  · intro he
    subst y
    have hdif := hv _ _ _ _ (hk.comp hl) htx huy hx' hy
    have ht₀ : Tendsto (fun j => M (k j) (p j) - M (k j) (t j)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Function.comp_apply,Real.norm_eq_abs,← Real.dist_eq,dist_comm] using htp
    have hu₀ : Tendsto (fun j => M (k j) (u j) - M (k j) (q j)) atTop (𝓝 0) := by
      apply tendsto_zero_iff_norm_tendsto_zero.mpr
      simpa only [Function.comp_apply,Real.norm_eq_abs,← Real.dist_eq] using huq
    have hl₀ : Tendsto (fun j => sample (M (k (l j))) (p (l j)) -
        sample (M (k (l j))) (q (l j))) atTop (𝓝 0) := by
      simpa only [Function.comp_apply,sub_add_sub_cancel,zero_add,add_zero,sample] using
        ((ht₀.comp hlt).add hdif).add (hu₀.comp hlt)
    exact (half_pos hd).not_ge (ge_of_tendsto hl₀
      ((hlt.eventually hpq).mono fun _ hj => hj.2.2.fall))
  filter_upwards [hlt.eventually hpq] with j hj
  exact ⟨hj.2.2,fun n hn => hu _ _ ⟨hj.1.trans hn.1,hn.2.trans hj.2.1⟩⟩

end UniqueCFT.Selection
