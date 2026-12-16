module

public import UniqueCFT.Lattice.Planar.Mixed.Cutoff
public import UniqueCFT.Lattice.Narrow.ConeShift
public import UniqueCFT.Lattice.Curve.Null
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Persistence of both transverse cones along a smooth interface
motion. An ordinary chart avoids the classical region. Contraction
of the cone is uniform in the initial cutoff, though the smallness
threshold for the displacement may depend on that cutoff. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.PlanePartition

open Set Narrow Metric Filter MeasureTheory
open scoped Topology

variable {U W V : Set ℂ} {q e z w : ℂ} {r κ t a : ℝ} {c : ℂ → ℝ}

private theorem near_inter {A O : Set ℂ} (hz : z ∈ closure A) (ho : IsOpen O) (hi : z ∈ O) :
    z ∈ closure (A ∩ O) := by
  apply _root_.mem_closure_iff.mpr
  intro B hb hB
  obtain ⟨w,hw,hw'⟩ := _root_.mem_closure_iff.mp hz (B ∩ O) (hb.inter ho) ⟨hB,hi⟩
  exact ⟨w,hw.1,hw',hw.2⟩

theorem either_side (h : PlanePartition U W V) (hw : Disjoint (ball q r) W)
    (hz : z ∈ ball q r) : z ∈ closure U ∨ z ∈ closure V := by
  have hd : Dense ((U ∪ W) ∪ V) :=
    Measure.dense_of_ae (μ := volume) (p := fun x => x ∈ (U ∪ W) ∪ V)
      (ae_iff.mpr h.seam.volume_zero)
  have hh := hd z
  rw [closure_union,closure_union] at hh
  have hm : W ⊆ (ball q r)ᶜ := disjoint_left.mp hw.symm
  exact hh.elim (fun he => .inl (he.resolve_right
    (fun hn => closure_minimal hm isOpen_ball.isClosed_compl hn hz))) Or.inr

theorem grow_cone (h : PlanePartition U W V) (hn : U.Nonempty)
    (hu : InwardCone U q r κ e) (hw : Disjoint (ball q r) W)
    (hc : Continuous c) (hr : ∀ z, c z ≤ r) (hp : ∀ z, 0 ≤ c z)
    (hl : ∀ z ∈ ball q r, ∀ w ∈ ball q r, c z - c w ≤ κ/4 * dist w z) :
    InwardCone (grow U V c) q (r/8) (min κ 1/4) e := by
  have hk := hu.width
  refine InwardCone.of_dense (by linarith only [hu.radius]) (by positivity) hu.unit ?_
  rintro p ⟨hz,hp'⟩ a ha w hm
  have hx := InwardCone.step_region hu.unit hp' ha hm
  have hy : p ∈ ball q r := ball_subset_ball (by linarith only [hu.radius]) hp'
  have hd : infDist p U ≤ c p := hz.elim
    (fun h => (infDist_zero_of_mem h).trans_le (hp p)) (fun h => h.2.le)
  by_cases he : w ∈ closure U
  · exact closure_mono (show U ⊆ grow U V c from subset_union_left) he
  have he' := (h.either_side hw hx).resolve_left he
  have hg := hu.decrease hn hy (hd.trans (hr _))
    ⟨ha.1,by linarith only [hu.radius,ha.2]⟩ hm ((infDist_pos_iff_notMem_closure hn).mp he)
  have hv : infDist w U < c w := by linarith only [hg,hd,hl p hy w hx]
  apply closure_mono (show V ∩ {x | infDist x U < c x} ⊆ grow U V c from subset_union_right)
  exact near_inter he' (isOpen_lt (continuous_infDist_pt U) hc) hv

theorem rest_cone (hn : U.Nonempty) (hu : InwardCone U q r κ e)
    (hv : InwardCone V q r κ (-e)) (hc : Continuous c) (hr : ∀ z, c z ≤ r)
    (hp : ∀ z, 0 ≤ c z)
    (hl : ∀ z ∈ ball q r, ∀ w ∈ ball q r, c z - c w ≤ κ/4 * dist w z) :
    InwardCone (rest U V c) q (r/8) (min κ 1/4) (-e) := by
  have hk := hu.width
  refine InwardCone.of_dense (by linarith only [hu.radius]) (by positivity) hv.unit ?_
  rintro p ⟨⟨hz,hd⟩,hp'⟩ a ha w hm
  have hx := InwardCone.step_region hv.unit hp' ha hm
  have hy : p ∈ ball q r := ball_subset_ball (by linarith only [hu.radius]) hp'
  have ha' : a ∈ Ioo 0 (2*r) := ⟨ha.1,by linarith only [hu.radius,ha.2]⟩
  have he : w ∈ closure V := hv.slide p
    ⟨subset_closure hz,ball_subset_ball (by linarith only [hu.radius]) hy⟩ a ha'
    (ball_subset_ball (mul_le_mul_of_nonneg_right
      (by linarith only [hk,min_le_left κ (1:ℝ)] : min κ 1/4 ≤ κ) ha.1.le) hm)
  apply near_inter he (isOpen_lt hc (continuous_infDist_pt U))
  change c w < infDist w U
  by_contra! hle
  have hg := hu.decrease hn hx (hle.trans (hr _)) ha' (InwardCone.step_reverse hm)
    ((hp p).trans_lt hd)
  linarith only [hd,hg,hle,hl w hx p hy]

theorem Cutoff.cones (c : Cutoff) (h : PlanePartition U W V) (hn : U.Nonempty)
    (hu : InwardCone U q r κ e) (hv : InwardCone V q r κ (-e))
    (hw : Disjoint (ball q r) W) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, InwardCone (grow U V (c.width t)) q (r/8) (min κ 1/4) e ∧
      InwardCone (rest U V (c.width t)) q (r/8) (min κ 1/4) (-e) := by
  obtain ⟨K,hK⟩ := c.smooth.contDiffOn.exists_lipschitzOnWith (by norm_num)
    (convex_closedBall q r) (isCompact_closedBall q r)
  have ht : Tendsto (fun t : ℝ => t*(K:ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_mul,id_eq] using
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).mul_const (K:ℝ)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hu.radius),
    ht.eventually_lt_const (show 0 < κ/4 by linarith only [hu.width])] with t ht hr hk
  have hp : 0 < t := ht
  have hc : Continuous (c.width t) := continuous_const.mul c.smooth.continuous
  have h₁ (z : ℂ) : c.width t z ≤ r :=
    (mul_le_of_le_one_right hp.le (c.range z).2).trans (le_of_lt hr)
  have h₂ (z : ℂ) : 0 ≤ c.width t z := mul_nonneg hp.le (c.range z).1
  have hl (z : ℂ) (hz : z ∈ ball q r) (w : ℂ) (hw' : w ∈ ball q r) :
      c.width t z - c.width t w ≤ κ/4 * dist w z := by
    have hh := hK.dist_le_mul _ (ball_subset_closedBall hz) _ (ball_subset_closedBall hw')
    rw [Real.dist_eq,dist_comm z w] at hh
    rw [width,width,←mul_sub]
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hh) hp.le).trans (by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right hk.le dist_nonneg)
  exact ⟨h.grow_cone hn hu hw hc h₁ h₂ hl,rest_cone hn hu hv hc h₁ h₂ hl⟩

end UniqueCFT.Entropy.Planar.PlanePartition
end
