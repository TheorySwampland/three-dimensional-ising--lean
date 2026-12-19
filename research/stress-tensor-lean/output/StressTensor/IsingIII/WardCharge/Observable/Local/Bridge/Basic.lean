module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Separation.Relative
public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Basic
import Mathlib.Tactic.FinCases

/-! Insert one field next to a marked point of a tube word. The sign of
the imaginary time displacement selects its position in the word. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Bridge

open OPE.Buffered.Tube QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTInfra.Foundation.Tube

variable {n : ℕ} {Λ : Type*}

/-- The spatial displacement is real, while the time coordinate selects
one of the two orders of the neighboring fields. -/
def kernel (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ) (i : Fin n)
    (z : Position n) (q : ℂ) (y : Fin 2 → ℝ) : ℂ :=
  let b := decide (0 < q.im)
  point (Separation.branch W l a i b)
    ((slot b i).insertNth (z i + ![q, (y 0 : ℂ), (y 1 : ℂ)]) z)

theorem offset_cons (b : Bool) (ε t : ℝ) (y : Fin 2 → ℝ) :
    offset b ε (Fin.cons t y) =
      ![(t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I, (y 0 : ℂ), (y 1 : ℂ)] := by
  funext j
  fin_cases j <;> simp [offset]
  rfl

theorem kernel_insert (W : JointDistribution 2 Λ) (l : Fin n → Λ) (a : Λ) (i : Fin n)
    (z : Position n) (b : Bool) {ε : ℝ} (hε : 0 < ε) (t : ℝ) (y : Fin 2 → ℝ) :
    kernel W l a i z ((t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I) y =
      point (Separation.branch W l a i b) (insertPoint b i z ε (Fin.cons t y)) := by
  have hb : decide (0 < ((t : ℂ) + (side b : ℂ) * (ε : ℂ) * Complex.I).im) = b := by
    cases b <;> simp [side, hε, hε.le]
  simp only [kernel, hb, insertPoint, offset_cons]

#check @kernel
#print axioms kernel
#check @offset_cons
#print axioms offset_cons
#check @kernel_insert
#print axioms kernel_insert

end StressTensor.IsingIII.WardCharge.Observable.Local.Bridge
end
