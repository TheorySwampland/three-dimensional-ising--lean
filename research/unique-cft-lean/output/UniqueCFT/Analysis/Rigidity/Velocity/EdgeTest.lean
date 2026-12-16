module

public import UniqueCFT.Analysis.Rigidity.Velocity.EdgeKKT
public import UniqueCFT.Analysis.Rigidity.Velocity.IncrementSpeed
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith

/-! The gradient test supplies a closed convex cone at each vertex.
The origin is fixed. Failure of the required polygon motion produces
a finite graph attaining a large optimal slope on every active edge. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Edge

open Set
open scoped RealInnerProductSpace Classical

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {F : E → ℝ} {S : Set E} {x : ι → E} {L D : ℝ}

def target (F : E → ℝ) (x : E) : Set E :=
  {u | (x = 0 → u = 0) ∧ 0 ≤ fderiv ℝ F x u}

theorem zero_mem (F : E → ℝ) (x : E) : 0 ∈ target F x := ⟨fun _ => rfl,by simp⟩

theorem target_zero (F : E → ℝ) : target F 0 = {0} :=
  Set.eq_singleton_iff_unique_mem.mpr ⟨zero_mem _ _,fun _ hu => hu.1 rfl⟩

theorem target_closed (F : E → ℝ) (x : E) : IsClosed (target F x) := by
  by_cases hx : x=0
  · rw [hx,target_zero]
    exact isClosed_singleton
  simpa [target,hx] using (isClosed_le (continuous_const (y := (0:ℝ))) (fderiv ℝ F x).continuous)

theorem target_convex (F : E → ℝ) (x : E) : Convex ℝ (target F x) := by
  intro u hu v hv a b ha hb _
  refine ⟨fun he => by simp [hu.1 he,hv.1 he],?_⟩
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha hu.2) (mul_nonneg hb hv.2)

theorem target_smul {x v : E} (h : v ∈ target F x) {a : ℝ} (ha : 0 ≤ a) :
    a • v ∈ target F x := by
  refine ⟨fun he => by rw [h.1 he,smul_zero],?_⟩
  rw [map_smul,smul_eq_mul]
  exact mul_nonneg ha h.2

abbrev Cone (F : E → ℝ) (L : ℝ) (x : ι → E) :=
  shift L x (fun i => target F (x i))

variable [Fintype ι] {w : ι → E} {p : ι → ι → ℝ}

theorem Extremal.orthogonal (h : Extremal x (Cone F L x) D w p) (i) :
    ⟪force p w i,w i+L • x i⟫ = 0 := by
  have hi : w i+L • x i ∈ target F (x i) := h.point i
  have h₀ := h.normal i (-(L • x i)) (by
    change -(L • x i)+L • x i ∈ target F (x i)
    rw [neg_add_cancel]
    exact zero_mem _ _)
  have h₂ := h.normal i (w i+(w i+L • x i)) (by
    change w i+(w i+L • x i)+L • x i ∈ target F (x i)
    rw [show w i+(w i+L • x i)+L • x i = (2:ℝ) • (w i+L • x i) by module]
    exact target_smul hi zero_le_two)
  rw [show -(L • x i)-w i = -(w i+L • x i) by module,inner_neg_right] at h₀
  rw [add_sub_cancel_left] at h₂
  exact (neg_nonneg.mp h₀).antisymm h₂

theorem Extremal.inward (h : Extremal x (Cone F L x) D w p) (i) {u : E}
    (hu : u ∈ target F (x i)) : 0 ≤ ⟪force p w i,u⟫ := by
  have hn := h.normal i (u-L • x i) (by
    change u-L • x i+L • x i ∈ target F (x i)
    rwa [sub_add_cancel])
  rwa [show u-L • x i-w i = u-(w i+L • x i) by module,inner_sub_right,h.orthogonal,
    sub_zero] at hn

theorem obstruction [FiniteDimensional ℝ E] (h₀ : 0 ∈ S) (hl : 1 ≤ L)
    (h : ¬Chain.MildSpeed S F (2*L)) :
    ∃ T : Finset E, 0 ∈ T ∧ (∀ x ∈ T,x ∈ S) ∧
      ∃ D > L-1/2, ∃ (w : ↥T → E) (p : ↥T → ↥T → ℝ),
        Extremal (fun i : ↥T => (i:E)) (Cone F L (fun i : ↥T => (i:E))) D w p := by
  by_contra hn
  apply h
  intro n q hq
  let T := insert (0:E) ((Finset.range (n+1)).image q)
  have ht : (0:E) ∈ T := Finset.mem_insert_self _ _
  have hq' (i) (hi : i ≤ n) : q i ∈ T :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem q (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi)))
  have hs (x) (hx : x ∈ T) : x ∈ S := by
    rcases Finset.mem_insert.mp hx with rfl|hh
    · exact h₀
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hh
    exact hq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hh : ∃ V : ↥T → E, (∀ i,V i ∈ target F i.val) ∧
      ∀ i j,Increment L (1/2) i.val j.val (V i) (V j) := by
    by_contra hf
    obtain ⟨D,hd,w,p,he⟩ := increment_extremal (x := fun i : ↥T => i.val)
      (S := fun i => target F i.val) Subtype.val_injective
      (fun i => target_convex _ _) (fun i => target_closed _ _)
      (fun i => ⟨_,zero_mem _ _⟩)
      ⟨⟨0,ht⟩,by rw [target_zero]; exact Bornology.isBounded_singleton⟩
      (by linarith only [hl]) hf
    exact hn ⟨T,ht,hs,D,hd,w,p,he⟩
  obtain ⟨V,hV,hi⟩ := hh
  let U x := if hx : x ∈ T then V ⟨x,hx⟩ else 0
  have he (x) (hx : x ∈ T) : U x = V ⟨x,hx⟩ := dite_eq_left hx
  have hu : U 0 = 0 := (he 0 ht).trans ((hV ⟨0,ht⟩).1 rfl)
  exact Increment.mild (S := (↑T:Set E)) ht (zero_le_one.trans hl) (le_refl (1/2)) hu
    (fun x hx y hy => by rw [he x hx,he y hy]; exact hi _ _)
    (fun x hx => by rw [he x hx]; exact (hV ⟨x,hx⟩).2) n q hq'

end UniqueCFT.Rigidity.Velocity.Edge
end
