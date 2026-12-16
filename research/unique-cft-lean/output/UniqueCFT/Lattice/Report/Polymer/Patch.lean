module

public import UniqueCFT.Lattice.Report.Polymer.Bound

/-! Finite summation over a set of hidden cells. Hidden alphabets
may depend on the site, and the index outside the summed set is kept. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Polymer

open QFTModel.Ising3D Filter
open scoped Classical Topology

variable {A X Y Z W : Type} {p i : Site} {J I S T : Finset Site} {n m : ℕ}
  {r t C D K L : ℝ}

abbrev HiddenState (H : Site → Type) := ∀ i : Site, H i
abbrev Patch (H : Site → Type) (I : Finset Site) := ∀ i : ↥I, H i.val

variable {H : Site → Type} {x y : HiddenState H}

def fill (x : HiddenState H) (z : Patch H I) : HiddenState H :=
  fun i => if h : i ∈ I then z ⟨i,h⟩ else x i

theorem fill_mem (x : HiddenState H) (z : Patch H I) (hi : i ∈ I) :
    fill x z i = z ⟨i,hi⟩ := dite_eq_left hi

theorem fill_out (x : HiddenState H) (z : Patch H I) (hi : i ∉ I) :
    fill x z i = x i := dite_eq_right hi

def splitPatch (H : Site → Type) (hi : i ∉ I) : Patch H (insert i I) ≃ H i × Patch H I where
  toFun z := (z ⟨i,Finset.mem_insert_self _ _⟩,fun j => z ⟨j.val,Finset.mem_insert_of_mem j.property⟩)
  invFun z := fun j => if h : j.val = i then h.symm ▸ z.1 else
    z.2 ⟨j.val,(Finset.mem_insert.mp j.property).resolve_left h⟩
  left_inv z := by
    funext j
    obtain ⟨j,hj⟩ := j
    by_cases h : j = i
    · subst j
      simp
    simp [h]
  right_inv z := by
    refine Prod.ext (by simp) ?_
    funext j
    have h : j.val ≠ i := fun e => hi (e ▸ j.property)
    simp [h]

theorem fill_split (x : HiddenState H) (hi : i ∉ I) (z : Patch H (insert i I)) :
    fill x z = fill (Function.update x i ((splitPatch H hi) z).1) ((splitPatch H hi) z).2 := by
  funext j
  by_cases e : j = i
  · subst j
    rw [fill_out _ _ hi,Function.update_self,fill_mem _ _ (Finset.mem_insert_self _ _)]
    rfl
  by_cases hj : j ∈ I
  · rw [fill_mem _ _ (Finset.mem_insert_of_mem hj),fill_mem _ _ hj]
    rfl
  rw [fill_out _ _ (by simp [e,hj]),fill_out _ _ hj,Function.update_of_ne e]

variable [∀ i, Fintype (H i)]

def total (I : Finset Site) (f : HiddenState H → ℂ) (x : HiddenState H) :=
  ∑ z : Patch H I, f (fill x z)

theorem total_insert (hi : i ∉ I) (f : HiddenState H → ℂ) (x : HiddenState H) :
    total (insert i I) f x = ∑ t : H i, total I f (Function.update x i t) := by
  let g (z : H i × Patch H I) := f (fill (Function.update x i z.1) z.2)
  rw [total]
  have he := (splitPatch H hi).sum_comp g
  rw [Fintype.sum_prod_type] at he
  exact (Finset.sum_congr rfl (fun z _ => congrArg f (fill_split x hi z))).trans he

theorem total_erase (hi : i ∈ I) (f : HiddenState H → ℂ) (x : HiddenState H) :
    total I f x = ∑ t : H i, total (I.erase i) f (Function.update x i t) := by
  simpa only [Finset.insert_erase hi] using total_insert (Finset.notMem_erase i I) f x

theorem total_empty (f : HiddenState H → ℂ) (x : HiddenState H) : total ∅ f x = f x := by
  have he (z : Patch H ∅) : fill x z = x := funext fun _ => fill_out _ _ (by simp)
  simp [total,he]

theorem total_agree (f : HiddenState H → ℂ) (h : ∀ i, i ∉ I → x i = y i) :
    total I f x = total I f y := by
  refine Finset.sum_congr rfl fun z _ => congrArg f ?_
  funext i
  by_cases hi : i ∈ I
  · rw [fill_mem _ _ hi,fill_mem _ _ hi]
  rw [fill_out _ _ hi,fill_out _ _ hi,h i hi]

theorem total_factor (f g : HiddenState H → ℂ)
    (h : ∀ x y, (∀ i, i ∉ I → x i = y i) → g x = g y) (x : HiddenState H) :
    total I (fun y => f y * g y) x = total I f x * g x := by
  rw [total,total,Finset.sum_mul]
  exact Finset.sum_congr rfl fun z _ => congrArg (_ * ·)
    (h (fill x z) x (fun _ hi => fill_out _ _ hi))

theorem total_add (f g : HiddenState H → ℂ) (x : HiddenState H) :
    total I (fun y => f y + g y) x = total I f x + total I g x := Finset.sum_add_distrib

theorem total_sum {ι : Type} (s : Finset ι) (f : ι → HiddenState H → ℂ) (x : HiddenState H) :
    total I (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, total I (f i) x :=
  Finset.sum_comm

end UniqueCFT.Report.Polymer
end
