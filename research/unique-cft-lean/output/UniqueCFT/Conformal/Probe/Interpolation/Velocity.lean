module

public import UniqueCFT.Conformal.Probe.Interpolation.Image
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The moving velocity is the displacement evaluated at the inverse
image of the current position. Its zero extension is Lipschitz even
across the patch boundary. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Metric
open scoped Classical NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {f g : X → X} {A B : X → X →L[ℝ] X}
  {H t s : ℝ} {x y : X}

/-- Velocity in image coordinates. Outside the time interval keep the
nearest endpoint value, so that continuity holds on the whole product. -/
def velocity (U : Set X) (f g : X → X) (t : ℝ) (y : X) : X :=
  if hy : y ∈ (fun z => line f g z (max 0 (min 1 t))) '' U then
    g (Classical.choose hy) - f (Classical.choose hy)
  else 0

private theorem clip_mem (t : ℝ) : max 0 (min 1 t) ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private theorem clip_eq (ht : t ∈ Icc (0 : ℝ) 1) : max 0 (min 1 t) = t := by
  rw [min_eq_right ht.2, max_eq_right ht.1]

theorem velocity_outside (ht : t ∈ Icc (0 : ℝ) 1)
    (hy : y ∉ (fun z => line f g z t) '' U) : velocity U f g t y = 0 := by
  unfold velocity
  split
  next h => exact (hy (by simpa only [clip_eq ht] using h)).elim
  · rfl

namespace Interpolation

variable (P : Interpolation U f g A B H)
include P

theorem velocity_at (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) :
    velocity U f g t (line f g x t) = g x - f x := by
  unfold velocity
  split
  next h =>
    obtain ⟨hz, he⟩ := Classical.choose_spec h
    have he' : line f g (Classical.choose h) t = line f g x t := by
      simpa only [clip_eq ht] using he
    rw [P.injective ht hz hx he']
  next h => exact (h ⟨x, hx, by rw [clip_eq ht]⟩).elim

theorem velocity_bound (t : ℝ) (y : X) : ‖velocity U f g t y‖ ≤ H := by
  unfold velocity
  split
  next h => exact P.displacement _ (Classical.choose_spec h).1
  · simpa only [norm_zero] using P.nonneg

variable [CompleteSpace X]

theorem velocity_compare (hE : Edge U f g H) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ U) (y : X) :
    dist (g x - f x) (velocity U f g t y) ≤ 2 * H * dist (line f g x t) y := by
  by_cases hy : y ∈ (fun z => line f g z t) '' U
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [P.velocity_at ht hz, dist_eq_norm]
    exact (P.difference hx hz).trans
      ((mul_le_mul_of_nonneg_left (P.lower ht hx hz) P.nonneg).trans_eq (by ring))
  · rw [velocity_outside ht hy, dist_zero_right]
    exact P.outside hE ht hx hy

theorem velocity_lipschitz (hE : Edge U f g H) (ht : t ∈ Icc (0 : ℝ) 1)
    (x y : X) :
    dist (velocity U f g t x) (velocity U f g t y) ≤ 2 * H * dist x y := by
  by_cases hx : x ∈ (fun z => line f g z t) '' U
  · obtain ⟨z, hz, rfl⟩ := hx
    rw [P.velocity_at ht hz]
    exact P.velocity_compare hE ht hz y
  by_cases hy : y ∈ (fun z => line f g z t) '' U
  · obtain ⟨z, hz, rfl⟩ := hy
    rw [dist_comm, dist_comm x, P.velocity_at ht hz]
    exact P.velocity_compare hE ht hz x
  · rw [velocity_outside ht hx, velocity_outside ht hy, dist_self]
    exact mul_nonneg (mul_nonneg zero_le_two P.nonneg) dist_nonneg

theorem velocity_time (hE : Edge U f g H) (ht : t ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) (x : X) :
    dist (velocity U f g t x) (velocity U f g s x) ≤ 2 * H * (|t - s| * H) := by
  have aux (t s : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1)
      (hx : x ∈ (fun z => line f g z t) '' U) :
      dist (velocity U f g t x) (velocity U f g s x) ≤ 2 * H * (|t - s| * H) := by
    obtain ⟨z, hz, rfl⟩ := hx
    rw [P.velocity_at ht hz]
    refine (P.velocity_compare hE hs hz _).trans ?_
    rw [dist_comm]
    exact mul_le_mul_of_nonneg_left (P.time_displacement hz s t)
      (mul_nonneg zero_le_two P.nonneg)
  by_cases hx : x ∈ (fun z => line f g z t) '' U
  · exact aux _ _ ht hs hx
  by_cases hy : x ∈ (fun z => line f g z s) '' U
  · rw [dist_comm, abs_sub_comm]
    exact aux _ _ hs ht hy
  · rw [velocity_outside ht hx, velocity_outside hs hy, dist_self]
    have h := P.nonneg
    positivity

theorem velocity_continuous (hE : Edge U f g H) :
    Continuous (fun z : ℝ × X => velocity U f g z.1 z.2) := by
  let F (z : ℝ × X) := velocity U f g z.1 z.2
  let D : Set (ℝ × X) := {z | z.1 ∈ Icc (0 : ℝ) 1}
  have hc : ContinuousOn F D := by
    have h := P.nonneg
    apply LipschitzOnWith.continuousOn (K := ⟨2 * H * (1 + H), by positivity⟩)
    apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    have hx' : x.1 ∈ Icc (0 : ℝ) 1 := hx
    have hy' : y.1 ∈ Icc (0 : ℝ) 1 := hy
    refine (dist_triangle _ (velocity U f g x.1 y.2) _).trans ?_
    refine (add_le_add (P.velocity_lipschitz hE hx' _ _)
      (P.velocity_time hE hx' hy' _)).trans ?_
    have h₁ : dist x.2 y.2 ≤ dist x y := le_max_right _ _
    have h₂ : |x.1-y.1| ≤ dist x y := by rw [← Real.dist_eq]; exact le_max_left _ _
    have h₃ := mul_nonneg zero_le_two h
    change _ ≤ (2 * H * (1 + H)) * dist x y
    exact (add_le_add (mul_le_mul_of_nonneg_left h₁ h₃)
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ h) h₃)).trans_eq (by ring)
  let a (z : ℝ × X) := (max 0 (min 1 z.1), z.2)
  have ha : Continuous a := by unfold a; fun_prop
  have hf := hc.comp_continuous ha (fun x => clip_mem x.1)
  have he : F ∘ a = fun z : ℝ × X => velocity U f g z.1 z.2 := by
    funext z
    simp only [Function.comp_apply, F, a, velocity, clip_eq (clip_mem _)]
  rwa [he] at hf

end Interpolation
end UniqueCFT.Probe
end
