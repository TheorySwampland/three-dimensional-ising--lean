module

public import UniqueCFT.Analysis.Rigidity.Velocity.GroveSelect
public import UniqueCFT.Analysis.Rigidity.Velocity.Grove
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Remove the prescribed displacement from each velocity, select
the remaining term along the real line, then restore the displacement.
An arbitrary family of half-spaces is allowed at each point. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Grove

open Set Metric LogBound
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def Motion (S : Set E) (H : E → Set (E × ℝ)) (C D : ℝ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (p A : ι → E) (z : ι → ℝ), (∀ i, p i ∈ S) →
    (∀ i j, ‖p i-p j‖ ≤ 20*|z i-z j|) →
    (∀ i j, ‖A i-A j-frequency (p i-p j) • (p i-p j)‖ ≤ 500*|z i-z j|) →
    ∃ V : ι → E, (∀ i, ∀ h ∈ H (p i), 0 ≤ ⟪h.1,V i+A i⟫+h.2) ∧
      (∀ i, ‖V i+A i-frequency (p i) • p i‖ ≤ C*‖p i‖) ∧
      ∀ i j, ‖V i-V j‖ ≤ D*|z i-z j|

def MotionSample (S : Set E) (H : E → Set (E × ℝ)) (C : ℝ) (N : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : ι → E), (∀ i, p i ∈ S) →
    ∀ s : Finset ι, s.card ≤ N →
      ∃ V : ι → E, (∀ i ∈ s, (∀ h ∈ H (p i), 0 ≤ ⟪h.1,V i⟫+h.2) ∧
        ‖V i-frequency (p i) • p i‖ ≤ C*‖p i‖) ∧
        ∀ i j, i ∈ s → j ∈ s →
          ‖V i-V j-frequency (p i-p j) • (p i-p j)‖ ≤ C*‖p i-p j‖

private def fiber (H : E → Set (E × ℝ)) (C : ℝ) (x a : E) :=
  closedBall (frequency x • x-a) (C*‖x‖) ∩
    {v | ∀ h ∈ H x, 0 ≤ ⟪h.1,v+a⟫+h.2}

private theorem fiber_iff {H : E → Set (E × ℝ)} {C : ℝ} {x a v : E} :
    v ∈ fiber H C x a ↔ (∀ h ∈ H x, 0 ≤ ⟪h.1,v+a⟫+h.2) ∧
      ‖v+a-frequency x • x‖ ≤ C*‖x‖ := by
  rw [fiber,mem_inter_iff,mem_closedBall,dist_eq_norm,
    show v-(frequency x • x-a) = v+a-frequency x • x by abel,and_comm]
  rfl

private theorem fiber_convex (H : E → Set (E × ℝ)) (C : ℝ) (x a : E) :
    Convex ℝ (fiber H C x a) := by
  refine (convex_closedBall _ _).inter ?_
  intro u hu v hv s t hs ht he h hh
  have h₁ := mul_nonneg hs (hu h hh)
  have h₂ := mul_nonneg ht (hv h hh)
  rw [inner_add_right] at h₁ h₂
  rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_smul_right]
  linarith only [h₁,h₂,congrArg (· * (⟪h.1,a⟫ + h.2)) he]

variable [FiniteDimensional ℝ E]

private theorem fiber_compact (H : E → Set (E × ℝ)) (C : ℝ) (x a : E) :
    IsCompact (fiber H C x a) := by
  refine (isCompact_closedBall _ _).inter_right ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun h => isClosed_iInter fun _ => isClosed_le continuous_const
    (((innerSL ℝ h.1).continuous.comp (continuous_id.add continuous_const)).add continuous_const)

theorem motion_of_sample (H : ℝ → E → Set (E × ℝ))
    (hs : ∀ N, ∃ C ≥ (1:ℝ), ∃ R > (0:ℝ), MotionSample (closedBall 0 R) (H C) C N) :
    ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∃ R > (0:ℝ), Motion (closedBall 0 R) (H C) C D := by
  obtain ⟨N,D,hD,sel⟩ := selection E
  obtain ⟨C,hC,R,hR,h⟩ := hs N
  let L := C*20+500
  have hL : 1 ≤ L := by unfold L; linarith only [hC]
  refine ⟨C,hC,D*L,one_le_mul_of_one_le_of_one_le hD hL,R,hR,?_⟩
  intro ι _ p A z hp hz ha
  let K := fun i => fiber (H C) C (p i) (A i)
  have hv : ∀ s : Finset ι, s.card ≤ N →
      ∃ W : ι → E, (∀ i ∈ s, W i ∈ K i) ∧
        ∀ i j, i ∈ s → j ∈ s → ‖W i-W j‖ ≤ L*|z i-z j| := by
    intro s hsize
    obtain ⟨U,hU,hu⟩ := h p hp s hsize
    refine ⟨fun i => U i-A i,fun i hi => fiber_iff.mpr ?_,fun i j hi hj => ?_⟩
    · rw [sub_add_cancel]
      exact hU i hi
    rw [sub_sub_sub_comm]
    let y := frequency (p i-p j) • (p i-p j)
    refine (norm_sub_le_norm_sub_add_norm_sub _ y _).trans ?_
    rw [norm_sub_rev y]
    exact (add_le_add ((hu i j hi hj).trans (mul_le_mul_of_nonneg_left (hz i j)
      (zero_le_one.trans hC))) (ha i j)).trans_eq (by rw [show L = C*20+500 from rfl,add_mul,mul_assoc])
  obtain ⟨V,hV,hz'⟩ := sel z K L (fun _ => fiber_compact _ _ _ _)
    (fun _ => fiber_convex _ _ _ _) (zero_le_one.trans hL) hv
  exact ⟨V,fun i => (fiber_iff.mp (hV i)).1,fun i => (fiber_iff.mp (hV i)).2,hz'⟩

end UniqueCFT.Rigidity.Velocity.Grove
end
