module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.View
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The three views at a collision are the full configuration, the
configuration with the last point removed, and the displacement between
the last mark and its chosen neighbor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

open Set
open scoped ContDiff

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem view_id (ι : Type*) [Fintype ι] [DecidableEq ι] :
    View (fun y : Config (Option ι) => y) :=
  ⟨contDiff_id,fun _ j => ⟨j,1,Or.inl rfl,fun _ => by rw [one_mul]⟩⟩

theorem view_drop [Nonempty ι] : View (drop (ι := ι)) := by
  refine ⟨(dropL ι).contDiff,?_⟩
  rintro y ⟨_|i,j⟩
  · refine ⟨(Classical.arbitrary ι,j),0,Or.inr (Or.inr rfl),fun t => ?_⟩
    funext k
    simp [drop]
  refine ⟨(i,j),1,Or.inl rfl,fun t => ?_⟩
  funext k
  rcases k with ⟨l,r⟩
  simp [drop,Pi.single_apply]

theorem view_gap (i : ι) : View (gap i) := by
  refine ⟨((placeL (Option ι) none).contDiff.sub
    (placeL (Option ι) (some i)).contDiff),?_⟩
  rintro y ⟨_|l,j⟩
  · refine ⟨j,1,Or.inl rfl,fun t => ?_⟩
    funext k
    simp [gap,place,Pi.single_apply]
    ring
  by_cases hl : i = l
  · subst l
    refine ⟨j,-1,Or.inr (Or.inl rfl),fun t => ?_⟩
    funext k
    simp [gap,place,Pi.single_apply]
    ring
  refine ⟨j,0,Or.inr (Or.inr rfl),fun t => ?_⟩
  funext k
  simp [gap,place,hl]

omit [DecidableEq ι] in
theorem gap_covered (S : Set (Config ι)) (i : ι) : Covered S i (radial (Fin 3)) (gap i) := by
  refine ⟨1,2,one_pos,zero_le_two,fun _ _ y _ hy => ⟨?_,le_rfl⟩⟩
  change 1 + radius i y ≤ 2
  linarith only [hy]

variable [Nontrivial ι] {S : Set (Config ι)}

theorem configuration_window (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    ∃ r A : ℝ, 0 < r ∧ 0 ≤ A ∧ ∀ x ∈ S, ∀ y : Config ι, dist y x ≤ r →
      size y ≤ A ∧ 2*r ≤ (separation ι).val y := by
  obtain ⟨r,hr,he⟩ : ∃ r : ℝ, 0 < r ∧ ∀ x ∈ S, 4*r ≤ (separation ι).val x := by
    rcases S.eq_empty_or_nonempty with hs | hs
    · exact ⟨1,one_pos,by simp [hs]⟩
    obtain ⟨u,hu,hm⟩ := hS.exists_isMinOn hs (separation ι).continuous.continuousOn
    refine ⟨(separation ι).val u/4,div_pos (hδ hu) (by norm_num),fun x hx => ?_⟩
    rw [mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)]
    exact hm hx
  obtain ⟨M,hM⟩ := hS.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (id : Config ι → Config ι) S)
  refine ⟨r,1+r+|M|,hr,by positivity,fun x hx y hy => ⟨?_,?_⟩⟩
  · have hh : ‖x‖ ≤ |M| := (hM x hx).trans (le_abs_self _)
    rw [dist_eq_norm] at hy
    unfold size
    linarith only [hy,hh,norm_le_norm_sub_add y x]
  have hw := (separation_stable ι).2 x y
  rw [dist_comm] at hw
  linarith only [hy,he x hx,hw]

theorem drop_covered (i : ι) (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    Covered S i (separation ι) drop := by
  obtain ⟨r,A,hr,hA,hw⟩ := configuration_window hS hδ
  refine ⟨r,A,hr,hA,fun x hx y hy hy' => ?_⟩
  obtain ⟨hu,hv⟩ := hw x hx (drop y) hy
  exact ⟨hu,by linarith only [hv,hy',hr]⟩

theorem full_covered (i : ι) (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    Covered S i (separation (Option ι)) (fun y => y) := by
  obtain ⟨r,A,hr,hA,hw⟩ := configuration_window hS hδ
  refine ⟨r,A+r,hr,by positivity,fun x hx y hy hy' => ?_⟩
  obtain ⟨hu,hv⟩ := hw x hx (drop y) hy
  have ht : dist (place y none) (place (drop y) i) = radius i y := dist_eq_norm _ _
  constructor
  · have he : ‖y‖ = max ‖drop y‖ ‖place y none‖ := by
      simpa only [extend_drop] using extend_norm (drop y) (place y none)
    have hp := norm_le_norm_sub_add (place y none) (place (drop y) i)
    rw [←dist_eq_norm,ht] at hp
    unfold size at hu ⊢
    rw [he,add_max]
    exact max_le (by linarith only [hu,hr])
      (by linarith only [hu,hp,hy',place_norm_le (drop y) i])
  have he : radius i y ≤ (separation (Option ι)).val (extend (drop y) (place y none)) := by
    refine separation_extend_iff.mpr ⟨by linarith only [hy',hv,hr],fun j => ?_⟩
    by_cases hj : i = j
    · subst j; exact ht.symm.le
    have hh := le_separation_iff.mp hv i j hj
    have hm := dist_triangle_left (place (drop y) i) (place (drop y) j) (place y none)
    rw [ht] at hm
    linarith only [hh,hm,hy']
  rwa [extend_drop] at he

end UniqueCFT.Rigidity.Profile.Short
end
