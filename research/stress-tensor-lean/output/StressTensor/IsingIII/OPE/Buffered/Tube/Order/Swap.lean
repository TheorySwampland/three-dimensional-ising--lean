module

public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Edge
public import StressTensor.IsingIII.OPE.Buffered.Tube.Order.Basic

/-! Adjacent insertion orders are related by the same transposition on
labels and spacetime points. In either order the old configuration and
relative displacement form global coordinates on the enlarged space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.OPE.Buffered.Tube

variable {n : ℕ}

/-- Exchange the new entry with its neighboring entry, preserving every
other slot. This applies equally to component labels and coordinates. -/
theorem swap_insertNth {α : Type*} (i : Fin n) (x : α) (f : Fin n → α) :
    ((slot true i).insertNth x f : Fin (n+1) → α) ∘ Equiv.swap i.castSucc i.succ =
      (slot false i).insertNth x f := by
  have kept (j : Fin (n+1)) (p : Fin n) {k : Fin (n+1)} (h : j.succAbove p = k) :
      (j.insertNth x f : Fin (n+1) → α) k = f p := by
    subst k
    exact Fin.insertNth_apply_succAbove _ _ _ _
  funext k
  change (i.succ.insertNth x f : Fin (n+1) → α) (Equiv.swap i.castSucc i.succ k) =
    (i.castSucc.insertNth x f : Fin (n+1) → α) k
  by_cases h : k = i.castSucc
  · subst k
    rw [Equiv.swap_apply_left, Fin.insertNth_apply_same, Fin.insertNth_apply_same]
  by_cases h' : k = i.succ
  · subst k
    rw [Equiv.swap_apply_right]
    exact (kept i.succ i (Fin.succAbove_succ_self i)).trans
      (kept i.castSucc i (Fin.succAbove_castSucc_self i)).symm
  rw [Equiv.swap_apply_of_ne_of_ne h h']
  exact (kept i.succ (i.predAbove k) (Fin.succ_succAbove_predAbove h')).trans
    (kept i.castSucc (i.predAbove k) (Fin.succAbove_predAbove h)).symm

theorem swap_insert (i : Fin n) (z : Position n) (u : Fin 3 → ℂ) :
    insertComplex true i z u ∘ Equiv.swap i.castSucc i.succ = insertComplex false i z u :=
  swap_insertNth i (z i + u) z

/-- Delete the inserted point and subtract its retained neighbor to recover
the displacement. No restriction to a particular tube is required. -/
def insertionHomeo (b : Bool) (i : Fin n) :
    (Position n × (Fin 3 → ℂ)) ≃ₜ Position (n+1) where
  toFun q := insertComplex b i q.1 q.2
  invFun y := (y ∘ (slot b i).succAbove, y (slot b i) - y ((slot b i).succAbove i))
  left_inv q := by
    simp only [insertComplex, Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same,
      Fin.insertNth_apply_succAbove, add_sub_cancel_left]
  right_inv y := by
    dsimp only [insertComplex, Function.comp_apply]
    rw [add_comm (y ((slot b i).succAbove i)), sub_add_cancel]
    exact Fin.insertNth_self_removeNth _ _
  continuous_toFun := (insertComplex_diff b i).continuous
  continuous_invFun := by
    have h (k : Fin (n+1)) : Continuous (fun y : Position (n+1) => y k) := continuous_apply k
    exact (continuous_pi fun k => h ((slot b i).succAbove k)).prodMk
      ((h (slot b i)).sub (h ((slot b i).succAbove i)))

theorem insertionHomeo_apply (b : Bool) (i : Fin n) (q : Position n × (Fin 3 → ℂ)) :
    insertionHomeo b i q = insertComplex b i q.1 q.2 := rfl

theorem insertionHomeo_symm_apply (b : Bool) (i : Fin n) (y : Position (n+1)) :
    (insertionHomeo b i).symm y =
      (y ∘ (slot b i).succAbove, y (slot b i) - y ((slot b i).succAbove i)) := rfl

#check @swap_insertNth
#print axioms swap_insertNth
#check @swap_insert
#print axioms swap_insert
#check @insertionHomeo
#print axioms insertionHomeo
#check @insertionHomeo_apply
#print axioms insertionHomeo_apply
#check @insertionHomeo_symm_apply
#print axioms insertionHomeo_symm_apply

end StressTensor.IsingIII.OPE.Buffered.Tube
end
