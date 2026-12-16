module

public import UniqueCFT.Analysis.Rigidity.Chain.Schedule
import Mathlib.Tactic.Choose

/-! Choose a single limit of all finite schedules. The common
ultrafilter contains the schedules visiting any prescribed finite
set of times. Thus both the height and every two-point estimate pass
to an actual Lipschitz path. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Chain.Drop

open Set Filter Metric
open scoped Topology Classical

variable {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {W : E → ℝ} {r B : ℝ} {x : E} (h : Drop W r B)

private def times (s : Finset ℝ) := s.filter (fun t => t ∈ Ioc (0:ℝ) 1)

private theorem visited {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ∀ᶠ s : Finset ℝ in atTop, t ∈ insert 0 (times s) := by
  filter_upwards [eventually_ge_atTop ({t} : Finset ℝ)] with s hs
  rcases ht.1.eq_or_lt with h|h
  · exact Finset.mem_insert.mpr (.inl h.symm)
  exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
    ⟨hs (Finset.mem_singleton_self _),h,ht.2⟩)

include h in
theorem path (hx : x ∈ closedBall (0:E) r) (hr : ‖x‖ + B*W x < r) :
    ∃ p : ℝ → E, p 0 = x ∧
      (∀ t ∈ Icc (0:ℝ) 1, p t ∈ closedBall (0:E) r ∧ W (p t) = (1-t)*W x) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, ‖p s - p t‖ ≤ B*W x*|s-t| := by
  choose q hq using fun u => h.visits hx hr (times u)
    (fun _ hi => (Finset.mem_filter.mp hi).2)
  let U := Ultrafilter.of (atTop : Filter (Finset ℝ))
  have hU : (U : Filter (Finset ℝ)) ≤ atTop := Ultrafilter.of_le _
  have hit (t) (ht : t ∈ Icc (0:ℝ) 1) :
      ∀ᶠ u in (U : Filter (Finset ℝ)), t ∈ insert 0 (times u) := (visited ht).filter_mono hU
  have ht (t) (hm : t ∈ Icc (0:ℝ) 1) :
      ∀ᶠ u in (U : Filter (Finset ℝ)), q u t ∈ closedBall (0:E) r :=
    (hit t hm).mono fun u hu => ((hq u).2 t hu).1
  have hp (t : ℝ) : ∃ y : E, t ∈ Icc (0:ℝ) 1 →
      y ∈ closedBall (0:E) r ∧ Tendsto (fun u => q u t) U (𝓝 y) := by
    by_cases hm : t ∈ Icc (0:ℝ) 1
    · have he : (U.map (fun u => q u t) : Filter E) ≤ 𝓟 (closedBall (0:E) r) := by
        rw [Ultrafilter.coe_map,le_principal_iff,mem_map]
        exact ht t hm
      obtain ⟨y,hy,hle⟩ := (isCompact_closedBall (0:E) r).ultrafilter_le_nhds _ he
      rw [Ultrafilter.coe_map] at hle
      exact ⟨y,fun _ => ⟨hy,hle⟩⟩
    exact ⟨x,fun h => (hm h).elim⟩
  choose p hp using hp
  refine ⟨p,?_,?_,?_⟩
  · exact tendsto_nhds_unique (hp _ (left_mem_Icc.mpr zero_le_one)).2
      (tendsto_const_nhds.congr fun u => (hq u).1.symm)
  · intro t hm
    obtain ⟨hy,hl⟩ := hp t hm
    have he := (h.continuous _ hy).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hl,ht t hm⟩)
    exact ⟨hy,tendsto_nhds_unique he (tendsto_const_nhds.congr'
      ((hit t hm).mono fun u hu => ((hq u).2 t hu).2.1.symm))⟩
  intro s hs t hm
  refine le_of_tendsto (((hp _ hs).2.sub (hp _ hm).2).norm) ?_
  filter_upwards [hit s hs,hit t hm] with u hu hv
  rcases le_total t s with hle|hle
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ((hq u).2 s hu).2.2.2 t hv hle
  rw [abs_sub_comm,norm_sub_rev,abs_of_nonneg (sub_nonneg.mpr hle)]
  exact ((hq u).2 t hv).2.2.2 s hu hle

end UniqueCFT.Rigidity.Chain.Drop
end
