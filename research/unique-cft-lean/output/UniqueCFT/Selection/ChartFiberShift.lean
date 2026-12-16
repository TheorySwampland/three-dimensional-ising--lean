module

public import UniqueCFT.Selection.ChartFiber
import Mathlib.Tactic.Linarith

/-! Stable base observations give two-sided invariance in the
compact fiber. Finite restarts can be tested at one precision at a
time and need no prescribed limiting state. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.ChartGrid

open Filter Set
open scoped Topology

variable {X Z : Type*} [MetricSpace X] [MetricSpace Z] {Y : ℝ → X}
    {G V : Set X} {x : X} {g : ChartGrid ℕ} {z : ℕ → Z} {K : Set Z}
    {j : ℕ → ℕ} (ha : ∀ j k, g.shift j k = j+k)

include ha

omit [MetricSpace Z] in
theorem stable_ahead (hs : StableOn Y G) (hx : x ∈ G) (hj : Tendsto j atTop atTop)
    (hy : Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun l => Y (g.time (j l + k))) atTop (𝓝 x) := by
  refine hs (g.time ∘ j) (fun l => g.time (j l + k)) _ hx ((g.time_atTop ha).comp hj)
    hy ⟨k*g.step,.of_forall fun l => ?_⟩
  rw [g.additive_time ha,Function.comp_apply,add_sub_cancel_left,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le)]

omit [MetricSpace Z] in
theorem stable_behind (hs : StableOn Y G) (hx : x ∈ G) (hj : Tendsto j atTop atTop)
    (hy : Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x)) (k : ℕ) :
    Tendsto (fun l => Y (g.time (j l - k))) atTop (𝓝 x) := by
  refine hs (g.time ∘ j) (fun l => g.time (j l - k)) _ hx ((g.time_atTop ha).comp hj)
    hy ⟨k*g.step,?_⟩
  filter_upwards [hj.eventually_ge_atTop k] with l hl
  have h := g.additive_time ha (j l - k) k
  rw [Nat.sub_add_cancel hl] at h
  rw [Function.comp_apply,h,sub_add_cancel_left,abs_neg,
    abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) g.step_pos.le)]

omit [MetricSpace Z] in
theorem stable_confined (hs : StableOn Y G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    (hj : Tendsto j atTop atTop) (hy : Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x)) (k : ℕ) :
    ∀ᶠ l in atTop, g.Confined Y V (j l) k := by
  by_contra! hn
  obtain ⟨l,hl,h⟩ := exists_seq_forall_of_frequently hn
  have he (m : ℕ) : ∃ t, t ∈ Icc (g.time (j (l m))) (g.time (g.shift (j (l m)) k)) ∧ Y t ∉ V :=
    by
      obtain ⟨t,ht,hu⟩ := not_forall₂.mp (h m)
      exact ⟨t,ht,hu⟩
  choose t ht ht' using he
  have hY := hs (g.time ∘ j ∘ l) t x hx (((g.time_atTop ha).comp hj).comp hl)
    (hy.comp hl) ⟨k*g.step,.of_forall fun m => by
      obtain ⟨h₁,h₂⟩ := ht m
      rw [g.shift_time] at h₂
      simp only [Function.comp_apply,abs_of_nonneg (sub_nonneg.mpr h₁)]
      linarith only [h₂]⟩
  obtain ⟨m,hm⟩ := (hY.eventually hv).exists
  exact ht' m hm

omit ha [MetricSpace X] [MetricSpace Z] in
theorem behind_atTop (hj : Tendsto j atTop atTop) (k : ℕ) :
    Tendsto (fun l => j l - k) atTop atTop :=
  tendsto_atTop.mpr fun n => (hj.eventually_ge_atTop (n+k)).mono fun _ h => by omega

theorem fiber_image (hK : IsCompact K) (hz : ∀ j, z j ∈ K)
    (hs : StableOn Y G) (hx : x ∈ G) (hv : V ∈ 𝓝 x)
    {D : Set Z} {T : Z → Z} (hd : IsClosed D) (hc : ContinuousOn T D)
    (h : ∃ t, ∀ j, t ≤ g.time j → g.Confined Y V j 1 → z j ∈ D ∧ T (z j) = z (j+1)) :
    g.fiber Y z x ⊆ D ∧ T '' g.fiber Y z x = g.fiber Y z x := by
  obtain ⟨t,ht⟩ := h
  have step {p : Z} {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
      (hy : Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x)) (hp : Tendsto (z ∘ j) atTop (𝓝 p)) :
      p ∈ D ∧ Tendsto (fun l => z (j l + 1)) atTop (𝓝 (T p)) := by
    have he := (((g.time_atTop ha).comp hj).eventually_ge_atTop t).and
      (stable_confined ha hs hx hv hj hy 1)
    have hm := he.mono fun _ hl => ht _ hl.1 hl.2
    have hm' := hm.mono fun _ hl => hl.1
    have hpD := hd.mem_of_tendsto hp hm'
    exact ⟨hpD,((hc p hpD).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨hp,hm'⟩)).congr' (hm.mono fun _ hl => hl.2)⟩
  constructor
  · rintro _ ⟨_,hj,hy,hp⟩
    exact (step hj hy hp).1
  ext p
  constructor
  · rintro ⟨_,⟨j,hj,hy,hp⟩,rfl⟩
    exact ⟨fun l => j l + 1,tendsto_atTop_mono (fun _ => Nat.le_succ _) hj,
      stable_ahead ha hs hx hj hy 1,(step hj hy hp).2⟩
  rintro ⟨j,hj,hy,hp⟩
  obtain ⟨q,_,k,hk,hq⟩ := hK.tendsto_subseq (fun l => hz (j l - 1))
  let u := fun l => j (k l) - 1
  have hu : Tendsto u atTop atTop := (behind_atTop hj 1).comp hk.tendsto_atTop
  have hh : Tendsto (Y ∘ g.time ∘ u) atTop (𝓝 x) :=
    (stable_behind ha hs hx hj hy 1).comp hk.tendsto_atTop
  refine ⟨q,⟨u,hu,hh,hq⟩,tendsto_nhds_unique_of_eventuallyEq (step hu hh hq).2
    (hp.comp hk.tendsto_atTop) ?_⟩
  filter_upwards [(hj.comp hk.tendsto_atTop).eventually_ge_atTop 1] with l hl
  exact congrArg z (Nat.sub_add_cancel hl)

theorem fiber_subsingleton (hs : StableOn Y G) (hx : x ∈ G)
    (h : ∀ ε > (0:ℝ), ∃ k : ℕ, ∃ q : Z, ∀ j : ℕ → ℕ, Tendsto j atTop atTop →
      Tendsto (Y ∘ g.time ∘ j) atTop (𝓝 x) → ∀ᶠ l in atTop, dist (z (j l+k)) q ≤ ε) :
    (g.fiber Y z x).Subsingleton := by
  have he (ε : ℝ) (hε : 0 < ε) : ∃ q : Z, ∀ p ∈ g.fiber Y z x, dist p q ≤ ε := by
    obtain ⟨k,q,hq⟩ := h ε hε
    refine ⟨q,?_⟩
    rintro p ⟨j,hj,hy,hp⟩
    apply le_of_tendsto (hp.dist tendsto_const_nhds)
    filter_upwards [hq _ (behind_atTop hj k) (stable_behind ha hs hx hj hy k),
      hj.eventually_ge_atTop k] with l hh hl
    rwa [Nat.sub_add_cancel hl] at hh
  intro p hp r hr
  by_contra hne
  obtain ⟨q,hq⟩ := he _ (show 0 < dist p r / 3 by linarith only [dist_pos.mpr hne])
  linarith only [hq p hp,hq r hr,dist_triangle_right p r q,dist_pos.mpr hne]

end UniqueCFT.Selection.ChartGrid
end
