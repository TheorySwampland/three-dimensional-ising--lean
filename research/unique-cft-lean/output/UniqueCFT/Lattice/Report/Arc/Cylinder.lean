module

public import UniqueCFT.Lattice.Report.Arc.Root
public import UniqueCFT.Lattice.Report.Arc.Balance

/-! A cylinder function with values in the finite coefficient algebra
canonically determines a localized tensor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type} [Fintype Y] [FiniteDimensional ℝ B] {S : Finset Site}
    {f : (Site → Y) → B}

theorem real_cylinder {g : (Site → Y) → ℝ} (h : Reads S g) : g ∈ localized Y := by
  classical
  by_cases hy : Nonempty Y
  · let _ := hy
    obtain ⟨C,hC⟩ := h.boxBound standard
    intro p
    obtain ⟨D,hD,hd⟩ := box_probes (Y := Y) standard p
    exact ⟨_,mul_nonneg hD hC.nonneg,hd hC⟩
  apply localized_iff.mpr
  exact fun _ => ⟨0,le_rfl,fun x => (hy ⟨x 0⟩).elim,fun _ x => (hy ⟨x 0⟩).elim⟩

def cylinder (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) : Local B Y :=
  let b := Module.finBasis ℝ B
  ∑ i, b i ⊗ₜ[ℝ] (⟨fun x => b.coord i (f x),real_cylinder (S := S)
    (fun x y hx => congrArg (b.coord i) (h x y hx))⟩ : ↥(localized Y))

theorem eval_cylinder (h : ∀ x y, (∀ i ∈ S, x i = y i) → f x = f y) (x : Site → Y) :
    eval x (cylinder h) = f x := by
  simp only [cylinder,map_sum,eval_tmul]
  exact (Module.finBasis ℝ B).sum_repr (f x)

end UniqueCFT.Report.Arc
end
