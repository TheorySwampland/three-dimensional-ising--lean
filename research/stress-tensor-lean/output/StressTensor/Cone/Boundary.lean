module

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith

/-! For an acute cone, strict pairing with its dual at every nonzero
point forces the containing linear space to be a line. The proof only
uses metric projection in the ambient real Hilbert space. -/

@[expose] public section
noncomputable section
namespace StressTensor.Cone

open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def Dual (C : Set E) (y : E) : Prop := ∀ x ∈ C, 0 ≤ ⟪x,y⟫

/-- A closed primal cone inside a linear space described by a predicate. -/
structure Cut (P : E → Prop) (C : Set E) : Prop where
  sub : ∀ {x y}, P x → P y → P (x - y)
  scalar : ∀ {x}, P x → ∀ r : ℝ, P (r • x)
  inside : ∀ {x}, x ∈ C → P x
  zero : 0 ∈ C
  add : ∀ {x y}, x ∈ C → y ∈ C → x + y ∈ C
  smul : ∀ {x}, x ∈ C → ∀ {r : ℝ}, 0 ≤ r → r • x ∈ C
  closed : IsClosed C

variable {P : E → Prop} {C : Set E} {x y : E}

omit [CompleteSpace E] in
theorem Cut.convex (h : Cut P C) : Convex ℝ C :=
  fun _ hu _ hv _ _ ha hb _ => h.add (h.smul hu ha) (h.smul hv hb)

/-- The two summands of a Moreau decomposition in the same sector. -/
theorem Cut.split (h : Cut P C) (hx : P x) :
    ∃ u ∈ C, ∃ v, P v ∧ Dual C v ∧ ⟪u,v⟫ = 0 ∧ x = u - v := by
  obtain ⟨u,hu,hp⟩ :=
    exists_norm_eq_iInf_of_complete_convex ⟨0,h.zero⟩ h.closed.isComplete h.convex x
  have hle := (norm_eq_iInf_iff_real_inner_le_zero h.convex hu).mp hp
  have ha : Dual C (u-x) := by
    intro w hw
    have hpw := hle (w+u) (h.add hw hu)
    rw [add_sub_cancel_right] at hpw
    rw [real_inner_comm,← neg_sub,inner_neg_left]
    exact neg_nonneg.mpr hpw
  refine ⟨u,hu,u-x,h.sub (h.inside hu) hx,ha,le_antisymm ?_ (ha u hu),?_⟩
  · have h0 := hle 0 h.zero
    rw [zero_sub,inner_neg_right] at h0
    rw [real_inner_comm,← neg_sub,inner_neg_left]
    exact h0
  · exact (sub_sub_cancel u x).symm

def Strict (P : E → Prop) (C : Set E) : Prop :=
  ∀ u ∈ C, ∀ v, P v → Dual C v → ⟪u,v⟫ = 0 → u = 0 ∨ v = 0

theorem Cut.no_perpendicular (h : Cut P C) (hstrict : Strict P C)
    (hu : x ∈ C) (hd : Dual C x) (hne : x ≠ 0) (hy : P y) (ho : ⟪x,y⟫ = 0) :
    y = 0 := by
  obtain ⟨u,huc,v,hv,hvd,huv,rfl⟩ := h.split hy
  rcases hstrict u huc v hv hvd huv with hu' | hv'
  · subst u
    rw [zero_sub, inner_neg_right,neg_eq_zero] at ho
    rw [zero_sub,(hstrict x hu v hv hvd ho).resolve_left hne,neg_zero]
  · subst v
    rw [sub_zero] at ho ⊢
    exact (hstrict u huc x (h.inside hu) hd ((real_inner_comm _ _).trans ho)).resolve_right hne

/-- It suffices to exhibit one nonzero point in the intersection with
the dual. No choice of basis and no compactness of the cone are needed. -/
theorem Cut.simple (h : Cut P C) (hstrict : Strict P C)
    (hpoint : ∃ u ∈ C, Dual C u ∧ u ≠ 0)
    (hx : P x) (hy : P y) (hne : x ≠ 0) (ho : ⟪x,y⟫ = 0) : y = 0 := by
  obtain ⟨u,hu,hd,hn⟩ := hpoint
  have hn' : ⟪u,x⟫ ≠ 0 := fun he => hne (h.no_perpendicular hstrict hu hd hn hx he)
  let c : ℝ := ⟪u,y⟫ / ⟪u,x⟫
  have hz : ⟪u,y-c • x⟫ = 0 := by
    rw [inner_sub_right,real_inner_smul_right,show c = _ from (rfl : c = ⟪u,y⟫ / ⟪u,x⟫),div_mul_cancel₀ _ hn',sub_self]
  have he := sub_eq_zero.mp (h.no_perpendicular hstrict hu hd hn
    (h.sub hy (h.scalar hx c)) hz)
  rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq] at ho
  have hc : c = 0 := (mul_eq_zero.mp ho).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))
  rw [he,hc,zero_smul]

end StressTensor.Cone
end
