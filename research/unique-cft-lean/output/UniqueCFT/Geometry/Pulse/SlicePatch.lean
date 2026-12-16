module

public import UniqueCFT.Geometry.Pulse.Slice
import Mathlib.Tactic.Linarith

/-!
# Matching part of a spacelike graph with a flat compact set

The prescribed graph part can be unbounded. A time bound separates
the distant pairs uniformly, leaving only one compact comparison. The
new graph can be clipped at the same global time bound.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Pulse.Slice

open Wedge Metric Set Filter
open scoped NNReal Topology

variable {E : Set Point} {K : Set ℂ} {M : ℝ}

def clip (f : Slice) (M : ℝ) : Slice where
  height z := min (max (f.height z) (-M)) M
  speed := f.speed
  strict := f.strict
  lip := (f.lip.max_const (-M)).min_const M

theorem clip_bound (f : Slice) (hM : 0 ≤ M) (z : ℂ) : |(f.clip M).height z| ≤ M :=
  abs_le.mpr ⟨le_min (le_max_right _ _) (neg_le_self hM), min_le_right _ _⟩

theorem clip_mem (f : Slice) {p : Point} (hp : p ∈ f.graph) (ht : |time p| ≤ M) :
    p ∈ (f.clip M).graph := by
  change min (max (f.height (position p)) (-M)) M = time p
  rw [hp,max_eq_left (abs_le.mp ht).1,min_eq_left (abs_le.mp ht).2]

private theorem space_bound (p : Point) : ‖p‖ ≤ ‖position p‖ + |time p| := by
  apply norm_le_of_mem_develop (show p ∈ develop (shadow p) from Subset.rfl)
  intro z hz
  have hu := norm_le_norm_sub_add z (position p)
  rw [← dist_eq_norm] at hu
  linarith only [hu, (show dist z (position p) ≤ |time p| from hz)]

private theorem uniform (hc : IsClosed E) (ht : ∀ p ∈ E, |time p| ≤ M)
    (hk : IsCompact K) (hs : ∀ p ∈ E, ∀ z ∈ K, spacelike p (plane z)) :
    ∃ C : ℝ≥0, C < 1 ∧ ∀ p ∈ E, ∀ z ∈ K, |time p| ≤ C * dist (position p) z := by
  obtain ⟨R,hR⟩ := hk.isBounded.exists_norm_le
  let D := closedBall (0 : Point) (R + 3*M) ∩ E
  have hD : IsCompact D := (isCompact_closedBall _ _).inter_right hc
  have hh : ∀ᶠ k in 𝓝 (1 : ℝ), ∀ t ∈ D ×ˢ K,
      |time t.1| < k * dist (position t.1) t.2 := by
    apply (hD.prod hk).eventually_forall_of_forall_eventually
    rintro ⟨p,z⟩ ⟨⟨_,hp⟩,hz⟩
    have ho : IsOpen {v : ℝ × Point × ℂ |
        |time v.2.1| < v.1 * dist (position v.2.1) v.2.2} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    apply ho.eventually_mem
    simpa only [mem_ofPred_eq,one_mul,position_plane,time_plane,sub_zero] using
      (spacelike_dist _ _).mp (hs p hp z hz)
  obtain ⟨k,hk₀,hk₁,hk₂⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_gt_nhds (show (1:ℝ)/2 < 1 by norm_num)).and hh).filter_mono nhdsWithin_le_nhds) :
      ∀ᶠ k in 𝓝[<] (1 : ℝ), k < 1 ∧ 1/2 < k ∧
        ∀ t ∈ D ×ˢ K, |time t.1| < k * dist (position t.1) t.2).exists
  refine ⟨⟨k, by linarith⟩,hk₀,fun p hp z hz => ?_⟩
  change |time p| ≤ k * dist (position p) z
  by_cases h : ‖p‖ ≤ R + 3*M
  · exact (hk₂ (p,z) ⟨⟨mem_closedBall.mpr (by rwa [dist_zero_right]),hp⟩,hz⟩).le
  have h₁ := norm_le_norm_sub_add (position p) z
  rw [← dist_eq_norm] at h₁
  have h₂ := mul_le_mul_of_nonneg_right hk₁.le (dist_nonneg (x := position p) (y := z))
  linarith only [h, space_bound p, h₁, h₂, ht p hp, hR z hz]

theorem patch_zero (f : Slice) (he : E ⊆ f.graph) (hc : IsClosed E) (hM : 0 ≤ M)
    (ht : ∀ p ∈ E, |time p| ≤ M)
    (hk : IsCompact K) (hs : ∀ p ∈ E, ∀ z ∈ K, spacelike p (plane z)) :
    ∃ g : Slice, E ⊆ g.graph ∧ plane '' K ⊆ g.graph ∧ ∀ z, |g.height z| ≤ M := by
  obtain ⟨C,hC,h⟩ := uniform hc ht hk hs
  let B := max C f.speed
  have hb : B < 1 := max_lt hC f.strict
  have h₁ : (C : ℝ) ≤ B := le_max_left C f.speed
  have h₂ : (f.speed : ℝ) ≤ B := le_max_right C f.speed
  have hw (p : Point) (hp : p ∈ E) (z : ℂ) (hz : z ∈ K) :
      dist (time p) (time (plane z)) ≤ B * dist (position p) (position (plane z)) := by
    rw [time_plane,position_plane,Real.dist_eq,sub_zero]
    exact (h p hp z hz).trans (mul_le_mul_of_nonneg_right h₁ dist_nonneg)
  have hE : ∃ g : Slice, E ∪ plane '' K ⊆ g.graph := by
    refine extend hb ?_
    rintro p (hp | ⟨z,hz,rfl⟩) q (hq | ⟨w,hw',rfl⟩)
    · rw [← he hp, ← he hq]
      exact (f.lip.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_right h₂ dist_nonneg)
    · exact hw p hp w hw'
    · rw [dist_comm,dist_comm (position _)]
      exact hw q hq z hz
    rw [time_plane,time_plane,dist_self]
    exact mul_nonneg B.coe_nonneg dist_nonneg
  obtain ⟨g,hg⟩ := hE
  refine ⟨g.clip M, fun p hp => g.clip_mem (hg (Or.inl hp)) (ht p hp),
    ?_,g.clip_bound hM⟩
  rintro _ ⟨z,hz,rfl⟩
  exact g.clip_mem (hg (Or.inr ⟨z,hz,rfl⟩)) (by simpa using hM)

end UniqueCFT.Geometry.Pulse.Slice
end
