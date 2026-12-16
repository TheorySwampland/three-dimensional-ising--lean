module

public import UniqueCFT.Entropy.Collar.Dual
public import UniqueCFT.Lattice.Loop.GuardCurve

/-! Restoring a seam on one or on both radial wings produces
another contracting domain. Only the guard front is removed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Collar.Band

open Entropy.Sweep Set Metric Filter Narrow
open scoped Topology

variable {s r t η : ℝ} {z : ℂ}

def filled (s r t η : ℝ) (i : Bool) :=
  base s r t η ∪ {z ∈ ball (0:ℂ) r | if i then t < dir z else dir z < t}

namespace Valid
variable (h : Valid s r t η)
include h

theorem filled_ball (i : Bool) : filled s r t η i ⊆ ball (0:ℂ) r :=
  union_subset h.base_ball (fun _ hz => hz.1)

omit h in
theorem filled_subset (i : Bool) :
    base s r t η ∪ openWing s r t η i ⊆ filled s r t η i :=
  union_subset_union_right _ (fun _ hz => ⟨hz.1,hz.2.2⟩)

theorem filled_open (i : Bool) : IsOpen (filled s r t η i) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases hb : z ∈ base s r t η
  · exact mem_of_superset (h.base_open.mem_nhds hb) subset_union_left
  have hn : z ≠ 0 := fun he => hb (he.symm ▸ ball_base _ _ _ _ (mem_ball_self h.inner))
  obtain ⟨hr,hi⟩ := hz.resolve_left hb
  have hh : ∀ᶠ w in 𝓝 z, if i then t < dir w else dir w < t := by
    cases i
    · exact (dir_continuous hn).eventually_lt continuousAt_const hi
    exact continuousAt_const.eventually_lt (dir_continuous hn) hi
  exact mem_of_superset (inter_mem (isOpen_ball.mem_nhds hr) hh) subset_union_right

theorem filled_inset (i : Bool) : Curve.Inset (filled s r t η i) 0 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with k hk z hz
  rw [smul_zero,sub_zero]
  have hr : k • z ∈ ball (0:ℂ) r := by
    have he := closure_ball_subset_closedBall (closure_mono (h.filled_ball i) hz)
    rw [mem_closedBall,dist_zero_right] at he
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hk.1]
    exact (mul_le_mul_of_nonneg_left he hk.1.le).trans_lt (mul_lt_of_lt_one_left h.pos hk.2)
  rw [filled,closure_union] at hz
  rcases hz with hb|hs
  · exact Or.inl (h.contract hk hb)
  by_cases he : z = 0
  · exact Or.inl (by rw [he,smul_zero]; exact ball_base _ _ _ _ (mem_ball_self h.inner))
  by_cases ht : dir z = t
  · refine Or.inl ?_
    change ‖k • z‖ < edge s r t η (k • z)
    rw [edge_scale hk.1,h.full (by rw [ht,sub_self,abs_zero]; exact (half_pos h.width).le)]
    rwa [mem_ball,dist_zero_right] at hr
  refine Or.inr ⟨hr,?_⟩
  rw [dir_scale hk.1]
  cases i
  · change dir z < t
    apply lt_of_not_ge
    intro hn
    obtain ⟨w,hw,hu⟩ := mem_closure_iff_nhds.mp hs _
      (continuousAt_const.eventually_lt (dir_continuous he) (hn.lt_of_ne (Ne.symm ht)))
    exact (show t < dir w from hw).asymm hu.2
  change t < dir z
  apply lt_of_not_ge
  intro hn
  obtain ⟨w,hw,hu⟩ := mem_closure_iff_nhds.mp hs _
    ((dir_continuous he).eventually_lt continuousAt_const (hn.lt_of_ne ht))
  exact (show dir w < t from hw).asymm hu.2

theorem filled_seam (i : Bool) :
    CurveCover (filled s r t η i \ (base s r t η ∪ openWing s r t η i)) := by
  apply h.base_curve.mono
  rintro z ⟨hz,hn⟩
  rw [h.base_open.frontier_eq]
  have hb : z ∉ base s r t η := fun hu => hn (.inl hu)
  obtain ⟨hr,hi⟩ := hz.resolve_left hb
  exact ⟨h.closure_of_le (le_of_not_gt fun he => hn (.inr ⟨hr,he,hi⟩)),hb⟩

theorem both_seam :
    CurveCover (ball (0:ℂ) r \ (base s r t η ∪ openWing s r t η false ∪ openWing s r t η true)) := by
  apply h.base_curve.mono
  rintro z ⟨hz,hn⟩
  rw [h.base_open.frontier_eq]
  rw [mem_ball,dist_zero_right] at hz
  refine ⟨?_,fun hu => hn (.inl (.inl hu))⟩
  by_contra hb
  rcases h.outside_open hz hb with hu|hu
  · exact hn (.inr hu)
  exact hn (.inl (.inr hu))

end Valid
end UniqueCFT.Geometry.Collar.Band
end
