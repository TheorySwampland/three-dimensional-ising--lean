module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A one-sided velocity bound in the norm of a translated map.
Increasing the scalar slope preserves it. Projecting the remaining
part onto a fixed complete convex set also preserves it. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity

open Set
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x y u v z : E} {L M m : ℝ}

def Increment (L m : ℝ) (x y u v : E) : Prop :=
  ‖v-u-L • (y-x)‖ ≤ (L-m)*‖y-x‖

theorem Increment.raise (h : Increment L m x y u v) (hl : L ≤ M) :
    Increment M m x y u v := by
  unfold Increment
  rw [show v-u-M • (y-x) = v-u-L • (y-x) - (M-L) • (y-x) by module]
  apply (norm_sub_le _ _).trans
  rw [norm_smul_of_nonneg (sub_nonneg.mpr hl)]
  exact (add_le_add_left h _).trans_eq (by ring)

theorem Increment.swap (h : Increment L m x y u v) : Increment L m y x v u := by
  unfold Increment
  rw [show u-v-L • (x-y) = -(v-u-L • (y-x)) by module,norm_neg,norm_sub_rev x y]
  exact h

theorem Increment.inner (h : Increment L m x y u v) :
    m*‖y-x‖^2 ≤ ⟪y-x,v-u⟫ := by
  have he := (abs_real_inner_le_norm (y-x) (v-u-L • (y-x))).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq] at he
  linarith only [(abs_le.mp he).1]

theorem Increment.norm (h : Increment L m x y u v) (hl : 0 ≤ L) :
    ‖v-u‖ ≤ (2*L-m)*‖y-x‖ := by
  calc
    _ = ‖v-u-L • (y-x) + L • (y-x)‖ := by rw [sub_add_cancel]
    _ ≤ _ := by
      apply (norm_add_le _ _).trans
      rw [norm_smul_of_nonneg hl]
      exact (add_le_add_left h _).trans_eq (by ring)

structure Body (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  nonempty : carrier.Nonempty
  complete : IsComplete carrier
  convex : Convex ℝ carrier

namespace Body

variable (B : Body E)

def project (v : E) : E :=
  (exists_norm_eq_iInf_of_complete_convex B.nonempty B.complete B.convex v).choose

theorem mem (v : E) : B.project v ∈ B.carrier :=
  (exists_norm_eq_iInf_of_complete_convex B.nonempty B.complete B.convex v).choose_spec.1

theorem minimizes (v : E) :
    ‖v-B.project v‖ = ⨅ y : B.carrier, ‖v-y‖ :=
  (exists_norm_eq_iInf_of_complete_convex B.nonempty B.complete B.convex v).choose_spec.2

theorem normal (v : E) {u : E} (hu : u ∈ B.carrier) :
    ⟪v-B.project v,u-B.project v⟫ ≤ 0 :=
  (norm_eq_iInf_iff_real_inner_le_zero B.convex (B.mem v)).mp (B.minimizes v) u hu

theorem nearest (v : E) {u : E} (hu : u ∈ B.carrier) :
    ‖B.project v-v‖ ≤ ‖u-v‖ := by
  rw [norm_sub_rev,B.minimizes,norm_sub_rev u]
  have h : BddBelow (range (fun y : B.carrier => ‖v-y‖)) :=
    ⟨0,forall_mem_range.mpr fun _ => norm_nonneg _⟩
  exact ciInf_le h ⟨u,hu⟩

theorem fixed (hu : u ∈ B.carrier) : B.project u = u := by
  have he := B.nearest u hu
  rw [sub_self,norm_zero] at he
  exact sub_eq_zero.mp (norm_eq_zero.mp (he.antisymm (norm_nonneg _)))

theorem firm (u v : E) :
    ‖B.project v - B.project u‖^2 ≤ ⟪v-u,B.project v - B.project u⟫ := by
  have hv := B.normal v (B.mem u)
  have hu := B.normal u (B.mem v)
  rw [← neg_sub (B.project v) (B.project u),inner_neg_right] at hv
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_sub_left] at hv hu ⊢
  linarith only [hu,hv]

theorem nonexpansive (u v : E) : ‖B.project v - B.project u‖ ≤ ‖v-u‖ := by
  have h := (B.firm u v).trans (real_inner_le_norm _ _)
  rw [sq] at h
  rcases (norm_nonneg (B.project v - B.project u)).eq_or_lt with he|he
  · exact he.symm.trans_le (norm_nonneg _)
  exact (mul_le_mul_iff_left₀ he).mp h

def adjust (L : ℝ) (x u : E) : E := L • x + B.project (u-L • x)

theorem adjust_mem (L : ℝ) (x u : E) : B.adjust L x u - L • x ∈ B.carrier := by
  rw [adjust,add_sub_cancel_left]
  exact B.mem _

theorem adjust_gap (L : ℝ) (x u : E) :
    B.adjust L x u - u = B.project (u-L • x) - (u-L • x) := by
  rw [adjust]
  module

theorem adjust_fixed (h : u-L • x ∈ B.carrier) : B.adjust L x u = u := by
  rw [adjust,B.fixed h,add_sub_cancel]

theorem adjust_near (h : v-L • x ∈ B.carrier) : ‖B.adjust L x u-u‖ ≤ ‖v-u‖ := by
  rw [B.adjust_gap,← sub_sub_sub_cancel_right v u (L • x)]
  exact B.nearest _ h

theorem adjust_increment (h : Increment L m x y u v) (hl : L ≤ M) :
    Increment M m x y (B.adjust M x u) (B.adjust M y v) := by
  have hh := h.raise hl
  unfold Increment
  rw [adjust,adjust,add_sub_add_comm,← smul_sub,add_sub_cancel_left]
  apply (B.nonexpansive _ _).trans
  rw [sub_sub_sub_comm,← smul_sub]
  exact hh

end Body
end UniqueCFT.Rigidity.Velocity
end
