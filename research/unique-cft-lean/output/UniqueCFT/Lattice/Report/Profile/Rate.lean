module

public import UniqueCFT.Analysis.Rigidity.Profile.Integer
public import UniqueCFT.Analysis.Rigidity.Profile.Coupling
public import UniqueCFT.Lattice.Report.Null.PowerBound

/-! Power laws for a pair of marks and a projected output. A strict
energy inequality absorbs all polynomial losses in the scale index.
The three energy-three slots give the value and derivative exponents
needed in the exterior flux calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile.Rate

open Rigidity.Profile Null Filter
open scoped Topology

set_option synthInstance.maxSize 4096

variable {V W Z X Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {b p m : ℕ} {a e f s : ℝ}
    {C : Y ≃L[ℝ] Y} {G : Grid (Fin 3) → Y}

theorem band (h : Scheme (V := Y) b (radial (Fin 3)) C G)
    (hc : ∀ n : ℕ, magnitude C n ≤ ‖F.symm.toContinuousLinearMap^n‖ *
      ‖A.toContinuousLinearMap^n‖ * ‖E.toContinuousLinearMap^n‖)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hm : (m:ℝ) < a+e-f) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : Grid (Fin 3), (b:ℝ)^n/2 ≤ ‖realPoint z‖ →
      ‖realPoint z‖ ≤ 4*(b:ℝ)^n → ((b:ℝ)^n)^m * ‖G z‖ ≤ ε :=
  h.annular m (power_decay (X := Y) A E F C
    hc ha he hf h.base hm)

theorem read_power (h : Scheme (V := Y) b (radial (Fin 3)) C G)
    (hc : ∀ n : ℕ, magnitude C n ≤ ‖F.symm.toContinuousLinearMap^n‖ *
      ‖A.toContinuousLinearMap^n‖ * ‖E.toContinuousLinearMap^n‖)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hs : 0 ≤ s) (hm : s < a+e-f) (P : (Y) →L[ℝ] X) :
    let g := fun y => P (kernel (V := Y) b C G y)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point (Fin 3), 1 ≤ ‖x‖ →
      ‖g x‖ ≤ K*‖x‖^(-s) ∧ ‖fderiv ℝ g x‖ ≤ K*‖x‖^(-(s+1)) :=
  h.read_decay hs (power_bound (X := Y) A E F C
    hc ha he hf h.base s hm) P

theorem far (h : Scheme (V := Y) b (radial (Fin 3)) C G)
    (hc : ∀ n : ℕ, magnitude C n ≤ ‖F.symm.toContinuousLinearMap^n‖ *
      ‖A.toContinuousLinearMap^n‖ * ‖E.toContinuousLinearMap^n‖)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hs : 0 ≤ s) (hm : s < a+e-f) (P : (Y) →L[ℝ] X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Grid (Fin 3), 1 ≤ ‖realPoint z‖ →
      ‖P (G z)‖ ≤ K*‖realPoint z‖^(-s) :=
  h.integer_decay hs (power_bound (X := Y) A E F C
    hc ha he hf h.base s hm) P

end UniqueCFT.Report.Profile.Rate
end
