module

public import UniqueCFT.Analysis.Rigidity.Chain.DropPath
public import UniqueCFT.Analysis.Rigidity.Passage
import Mathlib.Tactic.Positivity

/-! A descent of a power of the residual yields a path all the way
to the zero set. The path stays in the initial sublevel, and its
speed is bounded by that same power of the initial residual. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity

open Set Filter Metric
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {v : E → ℝ} {S : Set E}

theorem Descent.passage (d : Descent v) (hv : ∀ x, 0 ≤ v x) (hv₀ : v 0 = 0)
    (hc : ∀ᶠ x in 𝓝 (0:E), ContinuousAt v x) (hs : S ∈ 𝓝 (0:E)) :
    Passage S v (max d.B 1) d.α := by
  let W := fun x => (v x)^d.α
  have hw (x) : 0 ≤ W x := Real.rpow_nonneg (hv x) _
  have hw₀ : W 0 = 0 := by
    rw [show W 0 = (v 0)^d.α from rfl,hv₀,Real.zero_rpow d.pos.ne']
  have hcw : ∀ᶠ x in 𝓝 (0:E), ContinuousAt W x :=
    hc.mono fun _ h => h.rpow_const (Or.inr d.pos.le)
  obtain ⟨r,hr,hu⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp
    ((show ∀ᶠ x in 𝓝 (0:E), x ∈ S from hs).and (hcw.and d.step))
  have hd : Chain.Drop W r d.B := by
    refine ⟨d.cost,fun x hx => (hu hx).2.1.continuousWithinAt,fun x _ => hw x,?_⟩
    intro y hy hp
    refine (hu (ball_subset_closedBall hy)).2.2 ?_
    refine (hv y).lt_of_ne fun he => hp.ne ?_
    rw [show W y = (v y)^d.α from rfl,← he,Real.zero_rpow d.pos.ne']
  have he : ContinuousAt (fun x : E => ‖x‖+d.B*W x) 0 :=
    continuousAt_id.norm.add (continuousAt_const.mul hcw.self_of_nhds)
  filter_upwards [closedBall_mem_nhds (0:E) hr,he.eventually
    (eventually_lt_nhds (show ‖(0:E)‖+d.B*W 0 < r by simpa only [hw₀,mul_zero,norm_zero,
      add_zero] using hr))] with x hx hxr
  obtain ⟨p,hp,hpath,hl⟩ := hd.path hx hxr
  refine ⟨p,hp,?_,?_,?_⟩
  · have hz := (hpath _ (right_mem_Icc.mpr zero_le_one)).2
    rw [sub_self,zero_mul] at hz
    exact (hv (p 1)).eq_or_lt.resolve_right
      (fun h => (Real.rpow_pos_of_pos h d.α).ne' hz) |>.symm
  · intro t ht
    obtain ⟨hm,he⟩ := hpath t ht
    have hv' : v (p t) ≤ v x :=
      (Real.rpow_le_rpow_iff (hv _) (hv _) d.pos).mp
        (he.le.trans (mul_le_of_le_one_left (hw x) (sub_le_self _ ht.1)))
    exact ⟨(hu hm).1,hv'.trans (le_mul_of_one_le_left (hv _) (le_max_right _ _))⟩
  intro s hs' t ht
  exact (hl _ hs' _ ht).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (hw _)) (abs_nonneg _))

end UniqueCFT.Rigidity
end
