module

public import UniqueCFT.Entropy.Repair.Warp.Avoid
import Mathlib.Tactic.Linarith

/-! The two pressure readings share the order on the transformed
active sites. Adding the fixed lower plate changes only boundary
conventions, which are null in the orientation average. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair.Warp

open Set Real Filter Metric MeasureTheory Sweep Sweep.Anchor Geometry.RepairArc

variable {g : Bend} {r R s x β b ρ a N : ℝ} {z : ℂ} {K J : Set ℂ}
    {S : Finset Site → ℝ} {M : ℝ}

def history (g : Bend) (r s N : ℝ) (K : Set ℂ) :=
  (center s (theta r g.α) N ⁻¹' K) ∪ magnify N (Warp.first g)

namespace Section

variable (h : Section g r R s x β b ρ a)
include h

theorem excludes_last (hn : 0 < N) (hk : Side K N s x β) :
    magnify N (Warp.last g ρ) ⊆ (center s (theta r g.α) N ⁻¹' K)ᶜ := by
  rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩
  change center s (theta r g.α) N (N • bend w) ∉ K
  change g.rev w ∈ (g.plate ∪ ball (pole ρ) ρ) ∪ BackPlace.patch g at hw
  rcases hw with (hp|hd)|hp
  · exact mt (h.near hk (Or.inr hp.1)).mp (h.after (Or.inl hp))
  · exact h.outside hn hk hd
  exact mt (h.near hk (Or.inr (BackPlace.patch_box g hp))).mp (h.after (Or.inr hp))

theorem fits (hn : 0 < N) (hk : Side K N s x β) (hz : z ∈ g.active)
    (he : g.clock z = r) :
    Fits (magnify N (active g)) (magnify N (Warp.first g)) (magnify N (Warp.last g ρ))
      (history g r s N K) (time g N) (N • bend z) := by
  obtain ⟨hab,_,hbd⟩ := separated h.control
  refine ⟨(hk.measurable.preimage (center_measurable _ _ _)).union
    ((first_window g).magnify hn).measurable,subset_union_right,?_,?_,?_⟩
  · rintro u hu (hh|hh)
    · exact h.excludes_last hn hk hu hh
    exact disjoint_left.mp (Curve.scaled_disjoint hn hbd) hh hu
  · rintro _ ⟨_,⟨w,hw,rfl⟩,rfl⟩ ht
    rw [time_at g hn (old_active_height hw.1),time_at g hn (old_active_height hz),he] at ht
    refine Or.inl ((h.near hk (Or.inl (g.active_box hw.1))).mpr ?_)
    rw [oldRegion]
    split
    next hp =>
      have hp' := (pivot (g := g) (r := r)).mpr hp
      rw [on_left,sub_neg,sq_lt_sq₀ dist_nonneg h.r_pos.le]
      exact (g.front_left hp').mp (g.front_early h.interval hw.1.1 ht)
    next hp =>
      have hp' := lt_of_not_ge (mt (pivot (g := g) (r := r)).mp hp)
      have hg := (g.front_right hp').mp (g.front_early h.interval hw.1.1 ht)
      have hr : g.T-r = R := by rw [h.sum,add_sub_cancel_right]
      rw [h.on_right,←hr,sub_pos,sq_lt_sq₀ (g.positive (g.opposite h.interval)).le dist_nonneg]
      refine lt_of_le_of_ne hg (fun hh => ht.ne ?_)
      exact (g.right hw.1.1 hp'.le).2.mpr ((radiusAt_eq
        (g.rev_core hw.1.1).2.2 (g.positive (g.opposite h.interval))).mpr hh.symm)
  rintro u hu ht (hm|hm)
  · obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hu
    rw [time_at g hn (old_active_height hw.1),time_at g hn (old_active_height hz),he] at ht
    exact g.front_late h.interval hw.1.1 ht (h.front_of_old
      ((h.near hk (Or.inl (g.active_box hw.1))).mp hm))
  exact disjoint_left.mp (Curve.scaled_disjoint hn hab) hu hm

theorem pressure (hn : 0 < N) (hk : Side K N s x β) (hz : z ∈ g.active)
    (S : Finset Site → ℝ) :
    TwoSided.pressure S K (center s (theta r g.α) N (N • bend z)) =
      TwoSided.pressure S (history g r s N K) (N • bend z) := by
  refine Eq.trans (TwoSided.pressure_motion S (Circle.exp (- -theta r g.α))
    (N • (⟨-(s*sin (theta r g.α)),-(s*(1-cos (theta r g.α)))⟩ : ℂ))
    (A := center s (theta r g.α) N ⁻¹' K) (fun _ => Iff.rfl) _) ?_
  apply TwoSided.pressure_congr
  filter_upwards [h.clear hn hz] with u hu i hi
  refine ⟨Or.inl,fun hh => hh.elim id ?_⟩
  intro hm
  have hc := hu i hi
  obtain ⟨_,⟨w,hw,rfl⟩,he⟩ := hm
  rw [←he,center_scale] at hc
  rw [←he,mem_preimage]
  rcases hw with hp|hd
  · exact (h.near hk (Or.inl hp.1)).mpr (h.before hp hc.scale)
  exact h.inside hn hk hd

theorem compare (hn : 0 < N) (hk : Side K N s x β) (hj : Side J N s x β)
    (hz : z ∈ g.active) (he : g.clock z = r) (hs : Submodular S) (hm : SiteBound S M) :
    |TwoSided.pressure S K (center s (theta r g.α) N (N • bend z)) -
      TwoSided.pressure S J (center s (theta r g.α) N (N • bend z))| ≤
        payment g S ρ N (N • bend z) := by
  rw [h.pressure hn hk hz,h.pressure hn hj hz]
  exact (h.fits hn hk hz he).bound (h.fits hn hj hz he) hs hm ((active_window g).magnify hn)
    ((first_window g).magnify hn) ((last_window h.control).magnify hn)
    (measurable_time g N) (h.untied hn hz he)

end Section
end UniqueCFT.Entropy.Repair.Warp
end
