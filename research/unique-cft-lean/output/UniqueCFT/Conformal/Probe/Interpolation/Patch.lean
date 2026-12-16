module

public import UniqueCFT.Conformal.Probe.Interpolation.Support
public import UniqueCFT.Conformal.Probe.Buffer
import Mathlib.Tactic.Linarith

/-! A convex observation patch inside the working chart. Both directions
of the buffer comparison are needed: the interior test uses the forward
bound and the two endpoint tails use the reverse bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe

open Set Metric Observation.Collision

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]

/-- Data for a single supported deformation. The ambient derivative
bounds also apply on the boundary of the smaller patch. -/
structure Patch (D U : Set X) (f g : X → X) (A B : X → X →L[ℝ] X) (H : ℝ) : Prop where
  interpolation : Interpolation D f g A B H
  first : Measurable f
  last : Measurable g
  convex : Convex ℝ U
  isOpen : IsOpen U
  inside : closure U ⊆ D
  boundary : EqOn f g (frontier U)
  small : H < 1 / 2

namespace Patch

omit [BorelSpace X]

variable {D U : Set X} {f g : X → X} {A B : X → X →L[ℝ] X}
  {H r t : ℝ} {x : X} {n : ℕ} (P : Patch D U f g A B H)
include P

omit [FiniteDimensional ℝ X] in
theorem sub : U ⊆ D := subset_closure.trans P.inside

omit [FiniteDimensional ℝ X] in
theorem inner : Interpolation U f g A B H :=
  P.interpolation.restrict P.convex P.sub

theorem edge : Edge U f g H := P.interpolation.edge P.inside P.boundary

theorem image (ht : t ∈ Icc (0 : ℝ) 1) :
    (fun z => line f g z t) '' U = f '' U :=
  P.inner.image_eq P.edge P.small ht

theorem mem_image (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U) :
    line f g x t ∈ f '' U := by
  rw [← P.image ht]
  exact ⟨x, hx, rfl⟩

theorem open_image : IsOpen (f '' U) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨d, hd, hs⟩ := Metric.isOpen_iff.mp P.isOpen z hz
  have hb : closedBall z (d / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hd)).trans hs
  have ht : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
  refine ⟨d / 2 / 2, half_pos (half_pos hd), ball_subset_closedBall.trans ?_⟩
  simpa only [line_zero] using P.inner.covers_ball ht (half_pos hd).le hb

theorem forward (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r) (hx : x ∈ buffer U r) :
    line f g x t ∈ buffer (f '' U) (r / 4) := by
  have hb : closedBall x (r / 2) ⊆ U :=
    (closedBall_subset_ball (half_lt_self hr)).trans (ball_buffer hx)
  have hc := P.inner.covers_ball ht (half_pos hr).le hb
  rw [P.image ht, show r / 2 / 2 = r / 4 by ring] at hc
  exact buffer_of_ball (ball_subset_closedBall.trans hc)

theorem reverse (ht : t ∈ Icc (0 : ℝ) 1) (hx : x ∈ U)
    (hy : line f g x t ∈ buffer (f '' U) (2 * r)) : x ∈ buffer U r := by
  intro z hz
  obtain ⟨w, hw, hd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx
    (show U ≠ univ from fun h => hz (h.symm ▸ mem_univ z))
  have hw' := P.inside hw.1
  have hnot : line f g w t ∉ f '' U := by
    rw [← P.image ht]
    rintro ⟨y, hyy, he⟩
    have heq := P.interpolation.injective ht (P.sub hyy) hw' he
    exact hw.2 (P.isOpen.interior_eq.symm ▸ (show w ∈ U from heq ▸ hyy))
  have h₁ := hy _ hnot
  have h₂ := P.interpolation.upper ht (P.sub hx) hw'
  have h₃ : infDist x Uᶜ ≤ dist x z := infDist_le_dist_of_mem hz
  linarith

theorem forward_safe (ht : t ∈ Icc (0 : ℝ) 1) (hr : 0 < r)
    {z : Fin n → X} (hz : z ∈ safe U n r) :
    positions (line f g) z t ∈ safe (f '' U) n (r / 4) := by
  refine ⟨fun i j hji => ?_, fun i hi => P.forward ht hr (hz.2 i hi)⟩
  have h₁ := hz.1 i j hji
  have h₂ := P.inner.lower ht (buffer_subset hr (hz.2 i (mem_univ _)))
    (buffer_subset hr (hz.2 j (mem_univ _)))
  change _ ≤ dist (line f g (z i) t) (line f g (z j) t)
  linarith

theorem reverse_safe (ht : t ∈ Icc (0 : ℝ) 1) {z : Fin n → X}
    (hz : z ∈ univ.pi (fun _ => U))
    (hy : positions (line f g) z t ∈ safe (f '' U) n (2 * r)) :
    z ∈ safe U n r := by
  refine ⟨fun i j hji => ?_, fun i hi => P.reverse ht (hz i hi) (hy.2 i hi)⟩
  have h₁ := hy.1 i j hji
  change 2 * r ≤ dist (line f g (z i) t) (line f g (z j) t) at h₁
  have h₂ := P.inner.upper ht (hz i (mem_univ _)) (hz j (mem_univ _))
  linarith

end Patch
end UniqueCFT.Probe
end
