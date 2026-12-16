module

public import UniqueCFT.Entropy.Kosaki.Tensor.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-! The matrix of the projection onto the simultaneous orbit of a
finite tuple. Each entry commutes with the original real star algebra. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Kosaki

open Filter Set
open scoped RealInnerProductSpace Topology TensorProduct

namespace TensorModel.Row

abbrev Tuple (ι E : Type*) := PiLp 2 (fun _ : ι => E)

variable {E ι : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def diagonal (a : E →L[ℝ] E) : Tuple ι E →L[ℝ] Tuple ι E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => a.comp (PiLp.proj 2 (fun _ : ι => E) i))

omit [Fintype ι] in
theorem diagonal_apply (a : E →L[ℝ] E) (x : Tuple ι E) (i : ι) :
    diagonal a x i = a (x i) := rfl

variable [CompleteSpace E] (A : StarSubalgebra ℝ (E →L[ℝ] E)) (u : ι → E)

def orbit : Submodule ℝ (Tuple ι E) where
  carrier := {x | ∃ a ∈ A, ∀ i, x i = a (u i)}
  zero_mem' := ⟨0, zero_mem _,fun _ => rfl⟩
  add_mem' := by
    rintro x y ⟨a,ha,hx⟩ ⟨b,hb,hy⟩
    exact ⟨a+b,add_mem ha hb,fun i => by rw [PiLp.add_apply,hx,hy]; rfl⟩
  smul_mem' := by
    rintro c x ⟨a,ha,hx⟩
    exact ⟨c • a,A.smul_mem ha c,fun i => by rw [WithLp.ofLp_smul,Pi.smul_apply,hx]; rfl⟩

def support : ClosedSubmodule ℝ (Tuple ι E) :=
  ⟨(orbit A u).topologicalClosure, isClosed_closure⟩

def projection : Tuple ι E →L[ℝ] Tuple ι E := (support A u).toSubmodule.starProjection

theorem fixed : projection A u (WithLp.toLp 2 u) = WithLp.toLp 2 u :=
  Submodule.starProjection_eq_self_iff.mpr ((orbit A u).le_topologicalClosure
    (show WithLp.toLp 2 u ∈ orbit A u from ⟨1,one_mem _,fun _ => rfl⟩))

theorem invariant {a : E →L[ℝ] E} (ha : a ∈ A)
    {x : Tuple ι E} (hx : x ∈ support A u) : diagonal a x ∈ support A u := by
  refine closure_minimal ?_ ((support A u).isClosed.preimage
    (diagonal (ι := ι) a).continuous) hx
  rintro y ⟨b,hb,hy⟩
  apply (orbit A u).le_topologicalClosure
  exact ⟨a*b, mul_mem ha hb, fun i => by rw [diagonal_apply,hy]; rfl⟩

theorem diagonal_inner (a : E →L[ℝ] E) (x y : Tuple ι E) :
    ⟪diagonal a x, y⟫ = ⟪x,diagonal (star a) y⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, ContinuousLinearMap.star_eq_adjoint]
  exact Finset.sum_congr rfl fun i _ => (ContinuousLinearMap.adjoint_inner_right a (x i) (y i)).symm

theorem commute {a : E →L[ℝ] E} (ha : a ∈ A) (x : Tuple ι E) :
    projection A u (diagonal a x) = diagonal a (projection A u x) := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (invariant A u ha (Submodule.starProjection_apply_mem _ _))
  intro y hy
  rw [← map_sub, diagonal_inner]
  exact Submodule.starProjection_inner_eq_zero x _
    (invariant A u (star_mem ha) hy)

variable [DecidableEq ι]

def put (i : ι) : E →L[ℝ] Tuple ι E :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.single ℝ (fun _ => E) i)

omit [CompleteSpace E] [Fintype ι] in
theorem put_apply (i : ι) (x : E) (j : ι) : put i x j = if j = i then x else 0 :=
  PiLp.single_apply 2 E i x j

def entry (i j : ι) : E →L[ℝ] E :=
  (PiLp.proj 2 (fun _ : ι => E) i).comp ((projection A u).comp (put j))

theorem entry_apply (i j : ι) (x : E) : entry A u i j x = projection A u (put j x) i := rfl

theorem entry_mem (i j : ι) :
    entry A u i j ∈ (A : Set (E →L[ℝ] E)).centralizer := by
  intro a ha
  apply ContinuousLinearMap.ext
  intro x
  have hd : diagonal a (put j x) = put j (a x) := by
    apply PiLp.ext
    intro k
    rw [diagonal_apply, put_apply, put_apply]
    split <;> simp
  rw [mul_apply_eq_comp, mul_apply_eq_comp, entry_apply, entry_apply, ← hd, commute A u ha]
  rfl

theorem entry_sum (i : ι) : ∑ j, entry A u i j (u j) = u i := by
  have he : ∑ j, put j (u j) = WithLp.toLp 2 u := by
    apply PiLp.ext
    intro k
    change (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => E) k) (∑ j, put j (u j)) = u k
    rw [map_sum]
    change ∑ j, put j (u j) k = u k
    simp [put_apply]
  let f := (PiLp.proj 2 (𝕜 := ℝ) (fun _ : ι => E) i).comp (projection A u)
  change (∑ j, f (put j (u j))) = u i
  rw [← map_sum, he, show f (WithLp.toLp 2 u) = projection A u (WithLp.toLp 2 u) i from rfl, fixed]

end TensorModel.Row
end UniqueCFT.Entropy.Kosaki
end

