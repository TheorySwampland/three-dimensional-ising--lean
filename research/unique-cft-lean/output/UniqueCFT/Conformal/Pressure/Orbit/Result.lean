module

public import UniqueCFT.Conformal.Pressure.Orbit.Dual
public import UniqueCFT.Conformal.Pressure.Orbit.Score
public import UniqueCFT.Conformal.Pressure.Orbit.Cocycle

/-! Simultaneous vector realizations of the relative modular orbits
for both sides of a cut. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pressure

open UniqueCFT.Modular PulseWord.Algebra Orbit

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M : VonNeumannAlgebra H} {Ω ψ : H}

def leftOrbit (h' : UniqueCFT.Modular.Cyclic M.commutant Ω)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) : RelativeOrbit M Ω ψ where
  E := K M Ω ψ
  S := S M Ω ψ
  x := x M Ω ψ
  J := project M Ω ψ 0 1
  norm := by
    change ‖(x M Ω ψ).val‖ = 1
    rw [val_x h', norm_slot, hψ]
  contraction := project_contract M Ω ψ 0 1
  initial := by rw [project_apply, val_x h', slot_coord]
  graph := graph_x M Ω ψ hΩ
  score t ht := by
    rw [S, (corner M Ω ψ).resValue_eq _ ht, val_x h']
    exact left_score M Ω ψ ht

def oppositeOrbit (h : UniqueCFT.Modular.Cyclic M Ω)
    (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) : RelativeOrbit M.commutant Ω ψ where
  E := K M Ω ψ
  S := (S M Ω ψ).symplComp
  x := y M Ω ψ
  J := project M Ω ψ 1 0
  norm := by
    change ‖(y M Ω ψ).val‖ = 1
    rw [val_y h, norm_slot, hψ]
  contraction := project_contract M Ω ψ 1 0
  initial := by rw [project_apply, val_y h, slot_coord]
  graph := graph_y M Ω ψ hΩ
  score t ht := by
    refine (dual_resValue (algebra 2 M) (source Ω ψ) (y M Ω ψ) ht).trans ?_
    rw [val_y h]
    exact right_score M Ω ψ ht

theorem exists_orbits (h : UniqueCFT.Modular.Cyclic M Ω)
    (h' : UniqueCFT.Modular.Cyclic M.commutant Ω) (hΩ : ‖Ω‖ = 1) (hψ : ‖ψ‖ = 1) :
    ∃ (o : RelativeOrbit M Ω ψ) (o' : RelativeOrbit M.commutant Ω ψ),
      ∀ t : ℝ, motion (standard h h') t (o.real (-t)) = o'.real (-t) :=
  ⟨leftOrbit h' hΩ hψ, oppositeOrbit h hΩ hψ, cocycle h h' ψ⟩

end UniqueCFT.Entropy.Pressure
end

