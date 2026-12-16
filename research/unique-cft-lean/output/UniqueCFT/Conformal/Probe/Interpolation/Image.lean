module

public import UniqueCFT.Conformal.Probe.Interpolation.Basic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Tactic.Linarith

/-! The image of a patch stays fixed throughout a sufficiently small
deformation supported in its interior. This allows the same conditional
spin prior to be used at every path time. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Metric
open scoped NNReal

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {f g : X → X} {A B : X → X →L[ℝ] X}
  {H t s : ℝ} {x y : X}

/-- The displacement goes to zero at the edge with controlled speed.
This follows in particular from a Lipschitz change that vanishes on
the complement of U. -/
def Edge (U : Set X) (f g : X → X) (H : ℝ) : Prop :=
  ∀ x ∈ U, ∀ y ∉ U, ‖g x - f x‖ ≤ H * dist x y

omit [NormedSpace ℝ X] in
theorem edge_of_lipschitz (h : ∀ x y : X, ‖(g x - f x) - (g y - f y)‖ ≤ H * dist x y)
    (hs : ∀ y ∉ U, f y = g y) : Edge U f g H := by
  intro x _ y hy
  simpa only [hs y hy, sub_self, sub_zero] using h x y

namespace Interpolation

variable (P : Interpolation U f g A B H)
include P

omit P in
theorem between (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    dist (line f g x t) (line f g x s) ≤ ‖g x - f x‖ := by
  rw [dist_eq_norm, line, line, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg _) (abs_le.mpr ⟨by linarith [ht.1, hs.2],
    by linarith [ht.2, hs.1]⟩)

variable [CompleteSpace X]

/-- A ball in the original chart covers the half-sized ball in the
transformed chart. The argument works also in dimension zero. -/
theorem covers_ball (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ} (hr : 0 ≤ r)
    (hb : closedBall x r ⊆ U) :
    closedBall (line f g x t) (r / 2) ⊆ (fun z => line f g z t) '' U := by
  let c : ℝ≥0 := ⟨1/2, by norm_num⟩
  let R : (ContinuousLinearMap.id ℝ X).NonlinearRightInverse :=
    ⟨id, 1, fun _ => by simp, fun _ => rfl⟩
  have hA : ApproximatesLinearOn (fun z => line f g z t) (ContinuousLinearMap.id ℝ X) U c :=
    fun _ hu _ hv => P.near_id ht hu hv
  have hsur := hA.surjOn_closedBall_of_nonlinearRightInverse R hr hb
  have he : ((R.nnNorm : ℝ)⁻¹ - c) * r = r / 2 := by
    change ((1 : ℝ)⁻¹ - 1/2) * r = r / 2
    ring
  rw [he] at hsur
  exact hsur.trans (Set.image_mono hb)

/-- A point omitted from the image cannot be too close to the image of
a moving point. This will control the velocity extended by zero. -/
theorem outside (hE : Edge U f g H) (ht : t ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ U) (hy : y ∉ (fun z => line f g z t) '' U) :
    ‖g x - f x‖ ≤ 2 * H * dist (line f g x t) y := by
  have hn : ¬ closedBall x (2 * dist (line f g x t) y) ⊆ U := by
    intro hsub
    apply hy
    apply P.covers_ball ht (by positivity) hsub
    rw [mem_closedBall, dist_comm]
    linarith
  obtain ⟨z, hz, hout⟩ := Set.not_subset.mp hn
  have hdist : dist x z ≤ 2 * dist (line f g x t) y :=
    (dist_comm x z).trans_le (mem_closedBall.mp hz)
  refine (hE x hx z hout).trans ?_
  exact (mul_le_mul_of_nonneg_left hdist P.nonneg).trans_eq (by ring)

theorem image_subset (hE : Edge U f g H) (hH : H < 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ Icc (0 : ℝ) 1) :
    (fun z => line f g z s) '' U ⊆ (fun z => line f g z t) '' U := by
  rintro y ⟨x, hx, rfl⟩
  by_contra hn
  have he : line f g x t ≠ line f g x s := fun h => hn ⟨x, hx, h⟩
  have hd := dist_pos.mpr he
  have hu := P.outside hE ht hx hn
  nlinarith [between (f := f) (g := g) (x := x) ht hs]

theorem image_eq (hE : Edge U f g H) (hH : H < 1 / 2)
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun z => line f g z t) '' U = f '' U := by
  have hs : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  simpa only [line_zero] using
    Set.Subset.antisymm (P.image_subset hE hH hs ht) (P.image_subset hE hH ht hs)

end Interpolation
end UniqueCFT.Probe
end
