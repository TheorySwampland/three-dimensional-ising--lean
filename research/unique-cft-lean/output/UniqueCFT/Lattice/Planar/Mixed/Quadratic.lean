module

public import UniqueCFT.Lattice.Planar.Mixed.Nearest
public import UniqueCFT.Lattice.Planar.Mixed.Cutoff
public import UniqueCFT.Geometry.Kelvin.BallEstimate
public import UniqueCFT.Geometry.Kelvin.SmallShift
public import UniqueCFT.Geometry.Kelvin.NormalShift
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Changes of the graph distance by a small smooth field preserve
the two-sided quadratic bound and a fixed transverse margin. The
comparison uses the original tangent balls directly, without a
differentiable nearest-point map. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Metric Filter Geometry.Kelvin
open scoped Topology

variable {U W V : Set ℂ} {x p q n e : ℂ} {a b l : ℝ} {c : ℂ → ℝ}

theorem quadratic_shift (h : PlanePartition U W V) (hn : U.Nonempty)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (he : ‖e‖ = 1) (hb : b ∈ Ioc 0 1) (ha : 0 < a) (hc : Continuous c)
    (hm : ∀ z, c z ∈ Icc 0 (a/2)) (hs : SmallShift (closedBall q l) b c)
    (hx : x ∈ closure (grow U V c) ∩ closure (rest U V c)) (hl : x ∈ ball q l)
    (hd : infDist x U = dist x p) (hp : BallAt U p n a) (hh : b ≤ dot n e) :
    ∃ m, QuadraticAt (grow U V c) x m (16*(1+1/a)) ∧ b/2 ≤ dot m e := by
  obtain ⟨hx',_,hx''⟩ := h.at_level hc (fun z => (hm z).1) hx
  obtain ⟨v,hv,hzero,ht⟩ := hs x (ball_subset_closedBall hl)
  have ha' : x = p + c x • n := by rw [←hx']; exact hp.nearest ha hd
  have hg : ∀ᶠ y in 𝓝 x, 0 < c x → 0 < infDist y U := by
    by_cases h0 : 0 < c x
    · have hg := (continuous_infDist_pt U).continuousAt.eventually
        (lt_mem_nhds (h0.trans_eq hx'.symm))
      exact hg.mono fun _ hy _ => hy
    exact .of_forall fun _ hz => False.elim (h0 hz)
  refine normalize_shift hp.unit he hb hh hv (by positivity) hx'' ?_
  filter_upwards [hg,isOpen_ball.mem_nhds hl] with y hg hy
  have hu := abs_le.mp (ht y (ball_subset_closedBall hy))
  constructor
  · intro hy'
    have hl' : infDist y U ≤ c y := hy'.elim
      (fun h => (infDist_zero_of_mem h).trans_le (hm y).1) (fun h => h.2.le)
    have hw := (hp.outer_dist hn y).trans (add_le_add le_rfl hl')
    have hk := hp.upper ha ha' (hm x).2 ((hm y).2.trans (half_le_self ha.le)) hw
    linarith only [hk,hu.2]
  intro hy'
  rcases (hm x).1.eq_or_lt with hz|hz
  · have hxp : x = p := by rw [ha',←hz,zero_smul,add_zero]
    have hw := hp.lower_zero ha (show y ∉ U from fun h => hy' (.inl h))
    rw [hzero hz.symm,hxp,show dot 0 (y-p) = 0 by simp [dot]]
    linarith only [hw,sq_nonneg ‖y-p‖]
  have hi' := hi y hy ((infDist_pos_iff_notMem_closure hn).mpr (hg hz))
  have hk : c y ≤ infDist y U := le_of_not_gt fun h => hy' (.inr ⟨hi',h⟩)
  have hr : a + c y ≤ dist y (p-a • n) :=
    (add_comm a (c y)).le.trans
      ((add_le_add hk le_rfl).trans (hp.inner_dist ha _ (hg hz)))
  have hw := hp.lower ha ha' (hm x).1 (hm y).1 hr
  linarith only [hw,hu.1]

theorem Cutoff.quadratic (c : Cutoff) (h : PlanePartition U W V) (hn : U.Nonempty)
    (hi : ∀ z ∈ ball q l, z ∉ closure U → z ∈ V)
    (he : ‖e‖ = 1) (hb : b ∈ Ioc 0 1) (ha : 0 < a) (hl : 0 < l)
    (hr : ∀ p ∈ closure U ∩ closure V, p ∈ ball q l →
      ∃ n, BallAt U p n a ∧ b ≤ dot n e) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ closure (grow U V (c.width t)) ∩ closure (rest U V (c.width t)),
      x ∈ ball q (l/2) → ∃ m, QuadraticAt (grow U V (c.width t)) x m (16*(1+1/a)) ∧
        b/2 ≤ dot m e := by
  have hu := smallShift_eventually c.smooth (fun z => (c.range z).1)
    (isCompact_closedBall q l) (convex_closedBall q l) hb.1
  filter_upwards [hu,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos ha)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hl))] with t hs ht ht' ht'' x hx hx'
  have hp : 0 < t := ht
  have hm (z : ℂ) : c.width t z ∈ Icc 0 t :=
    ⟨mul_nonneg hp.le (c.range z).1,mul_le_of_le_one_right hp.le (c.range z).2⟩
  have hc : Continuous (c.width t) := continuous_const.mul c.smooth.continuous
  obtain ⟨hd,hv,_⟩ := h.at_level hc (fun z => (hm z).1) hx
  obtain ⟨p,hp,hs',he'⟩ := nearest_interface hn hi hx' hv
    (hd.trans_le ((hm x).2.trans (le_of_lt ht'')))
  obtain ⟨n,hn',hh⟩ := hr p hp hs'
  exact quadratic_shift h hn hi he hb ha hc
    (fun z => ⟨(hm z).1,(hm z).2.trans (le_of_lt ht')⟩) hs hx
    (ball_subset_ball (half_le_self hl.le) hx') he' hn' hh

end UniqueCFT.Entropy.Planar.PlanePartition
end
