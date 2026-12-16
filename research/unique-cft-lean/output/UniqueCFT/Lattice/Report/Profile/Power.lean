module

public import UniqueCFT.Lattice.Report.Profile.Rate
public import UniqueCFT.Analysis.Rigidity.Profile.Coupling
public import UniqueCFT.Lattice.Report.Null.PowerBound

/-! Power laws for a pair of marks and a projected output. A strict
energy inequality absorbs all polynomial losses in the scale index.
The three energy-three slots give the value and derivative exponents
needed in the exterior flux calculation. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open Rigidity.Profile Null Filter
open scoped Topology

set_option synthInstance.maxSize 4096

variable {V W Z X : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [CompleteSpace Z] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A : V ≃L[ℝ] V} {E : W ≃L[ℝ] W} {F : Z ≃L[ℝ] Z}
    {b p m : ℕ} {a e f s : ℝ}
    {G : Grid (Fin 3) → V →L[ℝ] W →L[ℝ] Z}

theorem band (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (radial (Fin 3)) (coupling A E F) G)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hm : (m:ℝ) < a+e-f) :
    ∀ ε > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ z : Grid (Fin 3), (b:ℝ)^n/2 ≤ ‖realPoint z‖ →
      ‖realPoint z‖ ≤ 4*(b:ℝ)^n → ((b:ℝ)^n)^m * ‖G z‖ ≤ ε :=
  Rate.band (Y := V →L[ℝ] W →L[ℝ] Z) h (coupling_power A E F) ha he hf hm

theorem read_power (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (radial (Fin 3)) (coupling A E F) G)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hs : 0 ≤ s) (hm : s < a+e-f) (P : (V →L[ℝ] W →L[ℝ] Z) →L[ℝ] X) :
    let g := fun y => P (kernel (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) G y)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point (Fin 3), 1 ≤ ‖x‖ →
      ‖g x‖ ≤ K*‖x‖^(-s) ∧ ‖fderiv ℝ g x‖ ≤ K*‖x‖^(-(s+1)) :=
  Rate.read_power (Y := V →L[ℝ] W →L[ℝ] Z) h (coupling_power A E F) ha he hf hs hm P

theorem far (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (radial (Fin 3)) (coupling A E F) G)
    (ha : PowerEstimate b p a A) (he : PowerEstimate b p e E) (hf : PowerEstimate b p f F)
    (hs : 0 ≤ s) (hm : s < a+e-f) (P : (V →L[ℝ] W →L[ℝ] Z) →L[ℝ] X) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z : Grid (Fin 3), 1 ≤ ‖realPoint z‖ →
      ‖P (G z)‖ ≤ K*‖realPoint z‖^(-s) :=
  Rate.far (Y := V →L[ℝ] W →L[ℝ] Z) h (coupling_power A E F) ha he hf hs hm P

theorem three_power (h : Scheme (V := V →L[ℝ] W →L[ℝ] Z) b (radial (Fin 3)) (coupling A E F) G)
    (ha : PowerEstimate b p 3 A) (he : PowerEstimate b p 3 E) (hf : PowerEstimate b p 3 F)
    (P : (V →L[ℝ] W →L[ℝ] Z) →L[ℝ] X) :
    let g := fun y => P (kernel (V := V →L[ℝ] W →L[ℝ] Z) b (coupling A E F) G y)
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : Point (Fin 3), 1 ≤ ‖x‖ →
      ‖g x‖ ≤ K*‖x‖^((-5/2):ℝ) ∧ ‖fderiv ℝ g x‖ ≤ K*‖x‖^((-7/2):ℝ) := by
  have ht := read_power h ha he hf (s := 5/2) (by norm_num) (by norm_num) P
  rw [show -((5:ℝ)/2) = -5/2 by ring,show -((5:ℝ)/2+1) = -7/2 by ring] at ht
  exact ht

end UniqueCFT.Report.Profile
end
