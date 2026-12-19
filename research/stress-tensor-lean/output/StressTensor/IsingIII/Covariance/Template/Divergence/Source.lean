module

public import StressTensor.IsingIII.Covariance.Template.Virial.Basic
public import StressTensor.IsingIII.Fluctuation.Move
import UniqueCFT.Lattice.Report.Projection.Decompose
import UniqueCFT.Lattice.Report.Null.TableParity

/-! On a finite spin support the increments in lexicographic order telescope
exactly. Recenter every increment at its updated spin to recover the total
change at the origin. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Divergence

open QFTModel.Ising3D
open UniqueCFT.Mixing
open StressTensor.IsingIII.Fluctuation (toggle)
open UniqueCFT.Report.Projection
open UniqueCFT.Report.Radial (past)
open UniqueCFT.Report.Null (box_negative)

variable {F : SpinConfiguration → ℝ} {r : ℕ}

private theorem ordered_local (lf : SpinLocal (box r) F) {j : Site} (hj : j ∈ box r) :
    SpinLocal (box r) (orderedChange false F j) := by
  intro σ τ h
  have he : ∀ x ∈ box r, earlier false j σ x = earlier false j τ x := by
    intro x hx
    simp only [earlier, h x hx]
  apply congrArg₂ (· - ·) _ (lf _ _ he)
  apply lf
  intro x hx
  by_cases h' : x = j
  · rw [h', Function.update_self, Function.update_self, h j hj]
  rw [Function.update_of_ne h', Function.update_of_ne h', he x hx]

private theorem telescoping (lf : SpinLocal (box r) F) (σ : SpinConfiguration) :
    ∑ j ∈ box r, orderedChange false F j σ = F σ - F (fun _ => false) := by
  let τ : SpinConfiguration := fun x => if x ∈ box r then σ x else false
  have he : ∀ x ∈ box r, σ x = τ x := fun x hx => (ite_eq_left hx).symm
  refine (Finset.sum_congr rfl fun j hj => ordered_local lf hj σ τ he).trans ?_
  rw [orderedChange_finite false F τ (box r) (fun _ hx => ite_eq_right hx), lf σ τ he]

private theorem total_reset
    (hz : ∀ σ, (∑ x ∈ box r, (shiftReading x F σ - shiftReading x F (toggle {0} σ))) = 0)
    (σ : SpinConfiguration) : ∑ x ∈ box r, change false F x σ = 0 := by
  have hs (x : Site) (τ : SpinConfiguration) : F (shift x τ) = shiftReading x F τ := by
    exact congrArg F (funext fun y => congrArg τ (add_comm x y))
  simp only [change, hs]
  cases h : σ 0 with
  | false =>
    rw [← h, Function.update_eq_self]
    simp
  | true =>
    have he : Function.update σ 0 false = toggle {0} σ := by
      funext x
      by_cases hx : x = 0 <;> simp [toggle, hx, h]
    rw [he]
    exact hz _

/-- If changing one spin has zero net effect on all translates that see it,
a local reading is a constant plus finitely many translation differences. -/
theorem exists_differences (lf : SpinLocal (box r) F)
    (hz : ∀ σ, (∑ x ∈ box r, (shiftReading x F σ - shiftReading x F (toggle {0} σ))) = 0) :
    ∃ G : Site → SpinConfiguration → ℝ,
      (∀ j ∈ box r, ∃ S : Finset Site, SpinLocal S (G j)) ∧
      ∀ σ, F σ - F (fun _ => false) =
        ∑ j ∈ box r, (shiftReading j (G j) σ - G j σ) := by
  let G (j : Site) := shiftReading (-j) (orderedChange false F j)
  refine ⟨G, fun j hj => ⟨_, (ordered_local lf hj).shift (-j)⟩, fun σ => ?_⟩
  have h₁ (j : Site) : shiftReading j (G j) σ = orderedChange false F j σ := by
    simp [G, shiftReading, add_assoc]
  have h₂ : ∑ j ∈ box r, G j σ = 0 := by
    refine Eq.trans ?_ (total_reset hz (Function.update (past false σ) 0 (σ 0)))
    refine Finset.sum_bij' (fun j _ => -j) (fun j _ => -j)
      (fun _ => box_negative) (fun _ => box_negative)
      (fun j _ => neg_neg j) (fun j _ => neg_neg j) ?_
    intro j _
    rw [source_change]
    exact congrArg (orderedChange false F j) (funext fun y => congrArg σ (add_comm y (-j)))
  rw [Finset.sum_sub_distrib, h₂, sub_zero, ← telescoping lf]
  exact Finset.sum_congr rfl fun j _ => (h₁ j).symm

end StressTensor.IsingIII.Covariance.Template.Divergence
end
