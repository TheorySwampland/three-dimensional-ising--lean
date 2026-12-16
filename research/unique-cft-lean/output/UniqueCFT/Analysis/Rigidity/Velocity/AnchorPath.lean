module

public import UniqueCFT.Analysis.Rigidity.Velocity.LogAnchor
public import UniqueCFT.Analysis.Rigidity.Velocity.CenterPath
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! On each finite path one can compare a genuinely admissible
velocity with a strongly monotone field. The error is proportional
to the distance from any of the prescribed anchors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ι : Type} [Fintype ι] [Nonempty ι]
    {S : Set E} {F : E → ℝ} {C ε : ℝ} {k : ℕ} {a V : ι → E} {u : ℝ → ℝ}

omit [Fintype ι] [Nonempty ι] in
theorem Anchors.fields (h : Anchors S F C ε k a V u) (hε : 0 ≤ ε) :
    ∃ v : E → E, (∀ x ∈ S, v x ∈ body F C x) ∧
      ∀ x : E, ∀ j, ∃ W, Nearby S v (1-ε) (8*ε) ‖x-a j‖ x W := by
  have hp : ∀ x, ∃ t, x ∈ S → t ∈ body F C x ∧
      ∀ j, ‖(t-V j)-Blend.ray u (x-a j)‖ ≤ 8*ε*‖x-a j‖ := by
    intro x
    by_cases hx : x ∈ S
    · obtain ⟨t,ht,he⟩ := h.2.2 x hx
      exact ⟨t,fun _ => ⟨(stage_start ht).1.vertex (.inr ()),he⟩⟩
    exact ⟨0,fun he => (hx he).elim⟩
  choose v hv using hp
  refine ⟨v,fun x hx => (hv x hx).1,fun x j => ⟨fun z => V j + Blend.ray u (z-a j),?_,?_⟩⟩
  · intro y z
    have hm := h.1.ray_mono hε (y-a j) (z-a j)
    rw [sub_sub_sub_cancel_right] at hm
    simpa only [add_sub_add_left_eq_sub] using hm
  intro z hz
  rw [norm_sub_rev,show v z - (V j + Blend.ray u (z-a j)) =
    (v z-V j)-Blend.ray u (z-a j) by abel]
  apply ((hv z hz).2 j).trans
  apply mul_le_mul_of_nonneg_left _ (by linarith only [hε])
  rw [add_comm]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem Anchors.path (h : Anchors S F C ε k a V u) (hε : 0 ≤ ε) :
    ∃ v : E → E, (∀ x ∈ S, v x ∈ body F C x) ∧
      ∀ (n : ℕ) (p : ℕ → E), (∀ i ≤ n, p i ∈ S) → ∃ U : ℕ → E,
      (∀ i ≤ n, ∀ j, ‖U i-v (p i)‖ ≤ 16*ε*‖p i-a j‖) ∧
      ∀ i < n, (1-73*ε)*‖p (i+1)-p i‖^2 ≤ ⟪p (i+1)-p i,U (i+1)-U i⟫ := by
  obtain ⟨v,hv,hw⟩ := h.fields hε
  refine ⟨v,hv,fun n p hp => ?_⟩
  choose j _ hj using fun i => Finset.univ.exists_min_image
    (fun t => ‖p i-a t‖) Finset.univ_nonempty
  let r (i : ℕ) := ‖p i-a (j i)‖
  have hd (i : ℕ) (_ : i < n) : r i ≤ r (i+1)+‖p (i+1)-p i‖ := by
    apply (hj i (j (i+1)) (Finset.mem_univ _)).trans
    rw [add_comm (r (i+1)) _,norm_sub_rev (p (i+1)) (p i)]
    exact norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hδ : 0 ≤ 8*ε := by linarith only [hε]
  obtain ⟨U,he,hm⟩ := Nearby.path hδ hp (fun _ _ => norm_nonneg _) hd (fun i _ => hw _ (j i))
  refine ⟨U,fun i hi t => ?_,fun i hi => ?_⟩
  · rw [show (16:ℝ)*ε = 2*(8*ε) by ring]
    exact (he i hi).trans (mul_le_mul_of_nonneg_left (hj _ _ (Finset.mem_univ _))
      (by linarith only [hε]))
  rw [show 1-73*ε = (1-ε)-9*(8*ε) by ring]
  exact hm i hi

end UniqueCFT.Rigidity.Velocity
end
