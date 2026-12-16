module

public import UniqueCFT.Lattice.Half.Disk
public import UniqueCFT.Entropy.Half.Count
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Uniform disk estimates at every strictly positive scale. Below
the fixed shell threshold, at most a fixed number of spin sites fit in
the disk, regardless of the frame or the previous record. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Half

open Sweep QFTModel.Ising3D Finset

theorem exists_disk_budget (ν : CriticalState) :
    ∃ e : ℝ, 0 < e ∧ ∀ (n : ℕ) (ω : Circle × ℂ) (d : ℝ), 0 < d →
      DiskBudget (planeBox n) (Pinned.profile (planeBoxLaw n) (planeBox n)) (position ω) e d := by
  obtain ⟨C,b,hC,hb,h⟩ := exists_planeDiskDomination ν
  let D := max 1 b
  let f := 2 * ((box (512 * D)).card * Real.log 2)
  refine ⟨max (2*C) f, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro n ω d hd c r hr P Q hP hQ hp hq
  rcases le_total D r with hl|hl
  · have ht := h.budget hb n ω c r hl P Q hP hQ hp hq
    exact ⟨ht.disjoint,fun Z hz => (ht.bound Z hz).trans (le_max_left _ _)⟩
  have hdis : Disjoint P Q := disjoint_left.mpr fun i hi hj => by
    linarith only [hd,hr,hp i hi,hq i hj]
  have hsize : P ⊆ P.filter (fun i => ‖position ω i - c‖ < 256 * D) := by
    intro i hi
    exact mem_filter.mpr ⟨hi,by linarith only [hd,hr,hl,hp i hi]⟩
  have hcard := (card_le_card hsize).trans (site_count ω P c D)
  refine ⟨hdis,fun Z hz => ?_⟩
  apply (remaining_le (planeBoxLaw n) hz hP hQ hdis).trans
  refine le_trans ?_ (le_max_right _ _)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card sdiff_subset |>.trans hcard))
      (Real.log_nonneg (by norm_num))) two_pos.le

end UniqueCFT.Entropy.Half
end
