module

public import UniqueCFT.Analysis.Rigidity.Profile.Short.Evaluation
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Projected
public import Mathlib.Topology.Algebra.Module.Multilinear.Topology

/-! Three projections for the collision identity. The middle
operator acts by its forward power on the inner reading and by the
inverse power on the free slot of the external reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Profile.Short

set_option synthInstance.maxSize 4096

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {V : ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    {Z X Y : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {b : ℕ} {δ : Gap κ} {A : ∀ i, V i ≃L[ℝ] V i} {F : Z ≃L[ℝ] Z}
    {U : X ≃L[ℝ] X} {T : Y ≃L[ℝ] Y}
    {f : Grid κ → ContinuousMultilinearMap ℝ V Z}
    {g : Grid κ → X →L[ℝ] Y →L[ℝ] Z}

def back {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V ≃L[ℝ] V) (n : ℕ) (v : V) := (A.symm.toContinuousLinearMap^n) v

theorem back_cancel (F : Z ≃L[ℝ] Z) (n : ℕ) (v : Z) :
    back F n ((F.toContinuousLinearMap^n) v) = v := by
  induction n generalizing v with
  | zero => simp [back]
  | succ n ih =>
    unfold back
    rw [pow_succ,mul_apply_eq_comp,pow_succ',mul_apply_eq_comp]
    change (F.symm.toContinuousLinearMap^n) (F.symm (F _)) = _
    rw [F.symm_apply_apply]
    exact ih _

variable [CompleteSpace Z]

def fixed (h : Scheme (V := ContinuousMultilinearMap ℝ V Z) b δ (manyCoupling A F) f)
    (v : ∀ i, V i) : Projection b δ Z where
  Input := ContinuousMultilinearMap ℝ V Z
  source := ⟨_,_,h⟩
  read := atTuple v

def free (h : Scheme (V := ContinuousMultilinearMap ℝ V Z) b δ (manyCoupling A F) f)
    (v : ∀ i, V i) (i : ι) : Projection b δ (V i →L[ℝ] Z) where
  Input := ContinuousMultilinearMap ℝ V Z
  source := ⟨_,_,h⟩
  read := atSlot v i

def binary (h : Scheme (V := X →L[ℝ] Y →L[ℝ] Z) b δ (coupling U T F) g)
    (x : X) (y : Y) : Projection b δ Z where
  Input := X →L[ℝ] Y →L[ℝ] Z
  source := ⟨_,_,h⟩
  read := atPair x y

omit [DecidableEq ι] in
theorem fixed_entry (h : Scheme (V := ContinuousMultilinearMap ℝ V Z) b δ (manyCoupling A F) f)
    (v : ∀ i, V i) (n : ℕ) (z : Grid κ) :
    (fixed h v).entry n z = (F.toContinuousLinearMap^n) (f z (fun i => back (A i) n (v i))) :=
  manyCoupling_iterate_inv A F n (f z) v

theorem free_entry (h : Scheme (V := ContinuousMultilinearMap ℝ V Z) b δ (manyCoupling A F) f)
    (v : ∀ i, V i) (i : ι) (n : ℕ) (z : Grid κ) (u : V i) :
    (free h v i).entry n z u = (F.toContinuousLinearMap^n)
      (f z (Function.update (fun j => back (A j) n (v j)) i (back (A i) n u))) := by
  refine (manyCoupling_iterate_inv A F n (f z) (Function.update v i u)).trans ?_
  congr 2
  funext j
  by_cases hj : j = i
  · subst j; simp only [Function.update_self]; rfl
  rw [Function.update_of_ne hj,Function.update_of_ne hj]
  rfl

theorem binary_entry (h : Scheme (V := X →L[ℝ] Y →L[ℝ] Z) b δ (coupling U T F) g)
    (x : X) (y : Y) (n : ℕ) (z : Grid κ) :
    (binary h x y).entry n z =
      (F.toContinuousLinearMap^n) (g z (back U n x) (back T n y)) :=
  coupling_iterate U.symm T.symm F.symm n (g z) x y

end UniqueCFT.Rigidity.Profile.Short
end
