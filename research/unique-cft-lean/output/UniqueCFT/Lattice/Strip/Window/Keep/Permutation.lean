module

public import UniqueCFT.Entropy.Kosaki.FiberExterior

/-! Regrouping the coordinates of a finite real fiber Hilbert space.
A single permutation may mix the two factors. Matrix entries on the
full product characterize intertwining of the corresponding actions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Keep

open Entropy.Kosaki Fiber

variable {W I V J : Type*} [Fintype W] [Fintype I] [Fintype V] [Fintype J]

theorem norm_sq (f : FiberSpace W I) : ‖f‖^2 = ∑ x : W × I, f x.1 x.2 ^ 2 := by
  rw [Fintype.sum_prod_type]
  exact norm_vector_sq (fun w i => f w i)

def changeIndex (e : W × I ≃ V × J) : FiberSpace W I ≃ₗᵢ[ℝ] FiberSpace V J where
  toLinearEquiv :=
    { toFun := fun f => vector fun v j => f (e.symm (v,j)).1 (e.symm (v,j)).2
      invFun := fun g => vector fun w i => g (e (w,i)).1 (e (w,i)).2
      left_inv := by
        intro f
        ext w i
        simp only [vector, PiLp.toLp_apply, Prod.mk.eta, Equiv.symm_apply_apply]
      right_inv := by
        intro g
        ext v j
        simp only [vector, PiLp.toLp_apply, Prod.mk.eta, Equiv.apply_symm_apply]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  norm_map' := by
    intro f
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq, norm_sq]
    exact e.symm.sum_comp (fun x => f x.1 x.2 ^ 2)

theorem changeIndex_apply (e : W × I ≃ V × J) (f : FiberSpace W I) (v : V) (j : J) :
    changeIndex e f v j = f (e.symm (v,j)).1 (e.symm (v,j)).2 := rfl

theorem changeIndex_at (e : W × I ≃ V × J) (f : FiberSpace W I) (x : W × I) :
    changeIndex e f (e x).1 (e x).2 = f x.1 x.2 := by
  rw [changeIndex_apply, Prod.mk.eta, Equiv.symm_apply_apply]

variable [DecidableEq W] [DecidableEq I] [DecidableEq V] [DecidableEq J]

def entry (X : Matrix I I ℝ) (x y : W × I) := if x.1 = y.1 then X x.2 y.2 else 0

theorem act_entries (X : Matrix I I ℝ) (f : FiberSpace W I) (x : W × I) :
    act W X f x.1 x.2 = ∑ y : W × I, entry X x y * f y.1 y.2 := by
  rw [act_apply_entry, Fintype.sum_prod_type_right]
  simp [entry, ite_mul]

theorem changeIndex_act (e : W × I ≃ V × J) (X : Matrix I I ℝ) (Y : Matrix J J ℝ)
    (h : ∀ x y, entry X x y = entry Y (e x) (e y)) (f : FiberSpace W I) :
    changeIndex e (act W X f) = act V Y (changeIndex e f) := by
  ext v j
  obtain ⟨x,hx⟩ := e.surjective (v,j)
  have he : ∀ x, changeIndex e (act W X f) (e x).1 (e x).2 =
      act V Y (changeIndex e f) (e x).1 (e x).2 := by
    intro z
    rw [changeIndex_at, act_entries X f z, act_entries Y _ (e z)]
    exact Fintype.sum_equiv e _ _ fun y => by rw [h z y, changeIndex_at]
  simpa only [hx] using he x

end UniqueCFT.StripWindow.Keep
end
