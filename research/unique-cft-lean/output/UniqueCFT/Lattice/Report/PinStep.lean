module

public import UniqueCFT.Lattice.Report.Reveal
public import UniqueCFT.Lattice.Report.Cell
import Mathlib.Tactic.Ring

/-! Condition one candidate on a complete microscopic pattern. Its own
letter then cancels. The pin can either be added to the common record
or moved into the arbitrary exterior. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report

open Mixing MeasureTheory QFTModel.Ising3D Seam
open Entropy (Pattern cylinder)
open Collar (pin pin_integral givenPins)
open scoped Classical

variable {ν : CriticalState} {D : ℕ} {z : Site}
  {J : Finset Site} {X : SpinConfiguration → ℝ} {K : Site → SpinConfiguration → ℝ}

def fixCell (K : Site → SpinConfiguration → ℝ) (z : Site) (w : Pattern (cell D z)) :=
  Function.update K z (pin w)

theorem peel (hz : z ∈ J) (X : SpinConfiguration → ℝ) (K : Site → SpinConfiguration → ℝ) :
    (fun σ => X σ * factors J K σ) =
      fun σ => X σ * factors (J.erase z) K σ * K z σ := by
  funext σ
  unfold factors
  rw [mul_assoc, Finset.prod_erase_mul _ _ hz]

theorem fixCell_factor (hz : z ∈ J) (X : SpinConfiguration → ℝ) (K : Site → SpinConfiguration → ℝ)
    (w : Pattern (cell D z)) :
    (fun σ => X σ * factors J (fixCell K z w) σ) =
      fun σ => X σ * pin w σ * factors (J.erase z) K σ := by
  rw [peel hz]
  funext σ
  have he : factors (J.erase z) (fixCell K z w) σ = factors (J.erase z) K σ := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [fixCell, Function.update_of_ne (Finset.mem_erase.mp hi).1]
  rw [he, fixCell, Function.update_self, mul_right_comm]

/-- This formulation also handles a pre-existing hard pin: only the
positive-mass continuations require a new comparison. -/
theorem peeled_conditional (hz : z ∈ J) (hl : SpinLocal (cell D z) (K z))
    (hn : ∀ σ, 0 ≤ K z σ) (w : Pattern (cell D z))
    (hp : 0 < ∫ σ in cylinder w, X σ * factors J K σ ∂ν.val.toMeasure)
    (f : SpinConfiguration → ℝ) :
    0 < (∫ σ, X σ * pin w σ * factors (J.erase z) K σ ∂ν.val.toMeasure) ∧
    givenPins ν w (fun σ => X σ * factors J K σ) f =
      weightedMean ν (fun σ => X σ * pin w σ * factors (J.erase z) K σ) f := by
  rw [peel hz] at hp ⊢
  have he : (fun σ => X σ * pin w σ * factors (J.erase z) K σ) =
      (fun σ => X σ * factors (J.erase z) K σ * pin w σ) := funext fun _ => mul_right_comm _ _ _
  rw [he]
  exact ⟨(pin_mul_positive ν w hl hn hp).trans_eq
    (pin_integral ν w (fun σ => X σ * factors (J.erase z) K σ)).symm,
      (givenPins_cancel ν w hl hp).trans (givenPins_eq_weighted ν w _ _)⟩

theorem fixed_conditional (hz : z ∈ J) (hl : SpinLocal (cell D z) (K z))
    (hn : ∀ σ, 0 ≤ K z σ) (w : Pattern (cell D z))
    (hp : 0 < ∫ σ in cylinder w, X σ * factors J K σ ∂ν.val.toMeasure)
    (f : SpinConfiguration → ℝ) :
    0 < (∫ σ, X σ * factors J (fixCell K z w) σ ∂ν.val.toMeasure) ∧
    givenPins ν w (fun σ => X σ * factors J K σ) f =
      weightedMean ν (fun σ => X σ * factors J (fixCell K z w) σ) f := by
  rw [fixCell_factor hz]
  exact peeled_conditional hz hl hn w hp f

end UniqueCFT.Report
end
