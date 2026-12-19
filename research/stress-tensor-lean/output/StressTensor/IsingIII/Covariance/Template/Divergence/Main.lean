module

public import StressTensor.IsingIII.Covariance.Template.Divergence.Source
public import StressTensor.IsingIII.Covariance.Template.Divergence.Reflection
import Mathlib.Tactic.Ring

/-! Both microscopic symmetries promote the absence of a net spin change
to two powers of decay on each side of a separated average. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Covariance.Template.Divergence

open QFTModel.Ising3D
open UniqueCFT.Mixing
open StressTensor.IsingIII.Fluctuation (toggle)

/-- If a spin flip at the origin has no net effect on the translates of
a fixed even reading, the reading carries two powers in separated averages.
This applies to constants as well as to nonconstant local differences. -/
theorem of_no_change {F : SpinConfiguration → ℝ} {r : ℕ}
    (lf : SpinLocal (box r) F) (ef : ∀ σ, F (fun x => !(σ x)) = F σ)
    (inv : ∀ σ, F (fun x => σ (-x)) = F σ)
    (hz : ∀ σ, (∑ x ∈ box r, (shiftReading x F σ - shiftReading x F (toggle {0} σ))) = 0) :
    Virial.Order 2 F := by
  obtain ⟨G, lg, hg⟩ := exists_differences lf hz
  let E (j : Site) (σ : SpinConfiguration) := G j σ + G j (fun x => !(σ x))
  have ee (j : Site) (σ : SpinConfiguration) : E j (fun x => !(σ x)) = E j σ := by
    simp only [E, Bool.not_not, add_comm]
  have hsum (σ : SpinConfiguration) :
      ∑ j ∈ box r, (shiftReading j (E j) σ - E j σ) = 2 * (F σ - F (fun _ => false)) := by
    have he (j : Site) : shiftReading j (E j) σ - E j σ =
        (shiftReading j (G j) σ - G j σ) +
          (shiftReading j (G j) (fun x => !(σ x)) - G j (fun x => !(σ x))) :=
      (sub_add_sub_comm _ _ _ _).symm
    simp only [he, Finset.sum_add_distrib, ← hg, ef, two_mul]
  let P (j : Site) (σ : SpinConfiguration) := (shiftReading j (E j) σ - E j σ) +
    (shiftReading j (E j) (fun x => σ (-x)) - E j (fun x => σ (-x)))
  have ho : ∀ j ∈ box r, Virial.Order 2 (P j) := by
    intro j hj
    obtain ⟨S, hS⟩ := lg j hj
    have le : SpinLocal S (E j) := by
      intro σ τ h
      exact congrArg₂ (· + ·) (hS σ τ h) (hS _ _ fun x hx => congrArg Bool.not (h x hx))
    exact symmetric_difference j le (ee j)
  have h := ((Virial.Order.finsetSum (box r) ho).scale (1 / 4)).add
    (.const (F (fun _ => false)))
  refine Eq.mp (congrArg (Virial.Order 2) (funext fun σ => ?_)) h
  simp only [P, Finset.sum_add_distrib, hsum, inv]
  ring

end StressTensor.IsingIII.Covariance.Template.Divergence
end
