module

public import UniqueCFT.Observation.Collision.Prediction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Explicit one-, two-, and three-point observables on fixed positions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision.Signals

open scoped Classical

variable {Ω X : Type*} [PseudoMetricSpace X] {n N : ℕ}
    (S : Signals Ω X) (g : Geometry) (v : X → ℝ)

/-- The isolated-pair observable after subtracting the reference derivative. -/
def centeredPair (x y : X) (σ : Ω) : ℝ := S.delta σ x * S.ξ σ y - S.pair x y

/-- Retain the isolated-pair subtraction exactly when isolation is
witnessed by the three fixed positions. -/
def triple (y : Fin 3 → X) (σ : Ω) : ℝ :=
  if g.isolated y 0 1 then S.centeredPair (y 0) (y 1) σ * S.ξ σ (y 2)
  else S.delta σ (y 0) * S.ξ σ (y 1) * S.ξ σ (y 2)

/-- Residual part of the observable for an arbitrary number of fixed labels. -/
def localDerivative (y : Fin n → X) (i j : Fin n) (σ : Ω) : ℝ :=
  v (y i) * (S.rawD σ y i - g.subtract y (S.rawK σ y) i j)

theorem observable_residual {b : Branch N} (h : ¬b.correction) (y : Fin b.removed → X) :
    S.observable v g b y = S.localDerivative g v y b.anchor b.partner := by
  funext σ
  rw [observable, ite_eq_right h, localDerivative]

theorem single_eq (y : Fin 1 → X) :
    S.localDerivative g v y 0 0 = fun σ => v (y 0) * S.delta σ (y 0) := by
  have h : ¬g.isolated y 0 0 := fun h => h.1 rfl
  funext σ
  simp [localDerivative, Geometry.subtract, h, rawD, rest]

theorem pair_eq {y : Fin 2 → X} (hd : g.small (dist (y 0) (y 1))) :
    S.localDerivative g v y 0 1 = fun σ => v (y 0) * S.centeredPair (y 0) (y 1) σ := by
  have h : g.isolated y 0 1 := by
    refine ⟨by decide, hd, ?_⟩
    intro i hi hj
    fin_cases i
    · exact (hi rfl).elim
    · exact (hj rfl).elim
  funext σ
  simp [localDerivative, Geometry.subtract, h, rawD, rawK, rest, Fin.prod_univ_two,
    centeredPair]

theorem triple_eq (y : Fin 3 → X) :
    S.localDerivative g v y 0 1 = fun σ => v (y 0) * S.triple g y σ := by
  funext σ
  rw [localDerivative]
  congr 1
  by_cases h : g.isolated y 0 1 <;>
    simp [Geometry.subtract, h, rawD, rawK, rest, Fin.prod_univ_three,
      centeredPair, triple] <;> ring

theorem correction_eq (d : Fin N) (y : Fin 2 → X) :
    S.observable v g (.cancellation d) y =
      fun _ => (v (y 0) - v (y 1)) * S.pair (y 0) (y 1) / 2 := by
  funext σ
  unfold observable
  rw [ite_eq_left (show (Branch.cancellation d).correction from trivial)]
  change (v (y 0) - v (y 1)) * S.rawK σ y 0 1 / 2 = _
  simp [rawK, rest, Fin.prod_univ_two]

end UniqueCFT.Observation.Collision.Signals
end
