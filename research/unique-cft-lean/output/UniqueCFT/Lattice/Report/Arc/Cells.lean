module

public import UniqueCFT.Lattice.Report.Arc.Balance
public import UniqueCFT.Lattice.Report.Seam.Safety
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Exact disintegration of the fine weight into cell weights. No
boundary cells are discarded when the insertion is moved through the
coarse operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D
open scoped Classical

variable {n : ℕ} (hn : 0 < n) {x z s : Site}

theorem shifted_cell : n • z + s ∈ Seam.cell n z ↔ s ∈ Seam.cell n 0 := by
  rw [Seam.mem_cell,Seam.mem_cell,add_sub_cancel_left,smul_zero,sub_zero]

theorem to_center (h : x ∈ Seam.cell n z) : x - n • z ∈ Seam.cell n 0 := by
  rw [Seam.mem_cell,smul_zero,sub_zero]
  exact Seam.mem_cell.mp h

include hn in
theorem cell_injective (s : Site) : Function.Injective (fun z : Site => n • z + s) := by
  intro a b hab
  have he := add_right_cancel hab
  funext i
  have hh := congrFun he i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hh
  exact mul_left_cancel₀ (by positivity : (n:ℤ) ≠ 0) hh

def cellWeight (w : Site →₀ ℝ) (s : Site) : Site →₀ ℝ :=
  Finsupp.comapDomain (fun z => n • z + s) w (cell_injective hn s).injOn

@[simp] theorem cellWeight_apply (w : Site →₀ ℝ) (s z : Site) :
    cellWeight hn w s z = w (n • z + s) := rfl

theorem weigh_cells {E : Type} [AddCommGroup E] [Module ℝ E]
    (w : Site →₀ ℝ) (f : Site → E) :
    (∑ s ∈ Seam.cell n 0, weigh (cellWeight hn w s) (fun z => f (n • z + s))) =
      weigh w f := by
  unfold weigh
  rw [Finset.sum_sigma' (σ := fun _ : Site => Site)]
  refine Finset.sum_bij (fun p _ => n • p.2 + p.1) ?_ ?_ ?_ ?_
  · intro p hp
    have hh := Finsupp.mem_support_iff.mp (Finset.mem_sigma.mp hp).2
    rw [cellWeight_apply] at hh
    exact Finsupp.mem_support_iff.mpr hh
  · rintro ⟨s,z⟩ h ⟨t,u⟩ h' he
    have hs : s ∈ Seam.cell n 0 := (Finset.mem_sigma.mp h).1
    have ht : t ∈ Seam.cell n 0 := (Finset.mem_sigma.mp h').1
    change n • z + s = n • u + t at he
    have hz : n • z + s ∈ Seam.cell n z := shifted_cell.mpr hs
    have hu : n • u + t ∈ Seam.cell n u := shifted_cell.mpr ht
    rw [he] at hz
    obtain rfl := Seam.cell_unique hz hu
    obtain rfl := add_left_cancel he
    rfl
  · intro x hx
    obtain ⟨z,hz⟩ := Seam.exists_cell hn x
    refine ⟨⟨x - n • z,z⟩,Finset.mem_sigma.mpr ⟨to_center hz,?_⟩,add_sub_cancel _ _⟩
    rw [Finsupp.mem_support_iff,cellWeight_apply,add_sub_cancel]
    exact Finsupp.mem_support_iff.mp hx
  · intro p _
    rfl

end UniqueCFT.Report.Arc
end
