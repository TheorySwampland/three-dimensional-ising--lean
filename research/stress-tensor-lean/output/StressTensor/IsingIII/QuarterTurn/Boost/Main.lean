module

public import StressTensor.IsingIII.QuarterTurn.Boost.Joint
public import StressTensor.IsingIII.QuarterTurn.Tube.Main
public import StressTensor.IsingIII.QuarterTurn.Geometry
public import UniqueCFT.Field.Ordered.TailMomentum
import UniqueCFT.Conformal.Modular.Bisognano.Boundary
import UniqueCFT.Field.Spectrum.Cone
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! The boost matrix is symmetric for the ordinary Fourier pairing
and preserves the spectral condition on all tail momenta. This identifies
the boosted joint vector with the point vector at the boosted argument. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.QuarterTurn.Boost

open Matrix MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped InnerProductSpace Topology

variable {n : ℕ}

theorem coordinates (t : ℝ) (x : Point 2) :
    Diamond.boostEquiv 0 t x =
      ![Real.cosh t * x 0 + Real.sinh t * x 1,
        Real.sinh t * x 0 + Real.cosh t * x 1, x 2] := by
  change Diamond.boostMatrix 0 t *ᵥ x = _
  funext j
  fin_cases j <;> norm_num [Diamond.boostMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

theorem future (t : ℝ) {x : Point 2} (hx : x ∈ closedFutureCone 2) :
    Diamond.boostEquiv 0 t x ∈ closedFutureCone 2 := by
  have h : ![Real.cosh t, Real.sinh t, 0] ∈ closedFutureCone 2 := by
    refine ⟨(Real.cosh_pos t).le, ?_⟩
    rw [square_eq]
    simp only [Fin.sum_univ_two]
    change -(Real.cosh t) ^ 2 + ((Real.sinh t) ^ 2 + (0 : ℝ) ^ 2) ≤ 0
    linarith only [Real.cosh_sq_sub_sinh_sq t]
  refine ⟨?_, ?_⟩
  · rw [coordinates]
    simpa [Fin.sum_univ_three] using future_pair h hx
  have he : square (Diamond.boostEquiv 0 t x) = square x := by
    rw [square_eq, square_eq, coordinates]
    simp only [Fin.sum_univ_two]
    change -(Real.cosh t * x 0 + Real.sinh t * x 1) ^ 2 +
        ((Real.sinh t * x 0 + Real.cosh t * x 1) ^ 2 + (x 2) ^ 2) =
      -(x 0) ^ 2 + ((x 1) ^ 2 + (x 2) ^ 2)
    linear_combination ((x 1) ^ 2 - (x 0) ^ 2) * Real.cosh_sq_sub_sinh_sq t
  exact he.trans_le hx.2

theorem tail (t : ℝ) {p : Config 2 n}
    (hp : ∀ i, GNS.tailMomentum p i ∈ closedFutureCone 2) (i : Fin n) :
    GNS.tailMomentum (lift n t p) i ∈ closedFutureCone 2 := by
  simpa only [GNS.tailMomentum, lift_apply, map_sum] using future t (hp i)

theorem pairing (t : ℝ) (p x : Config 2 n) :
    (∑ i, ∑ j, p i j * lift n t x i j) = ∑ i, ∑ j, lift n t p i j * x i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [lift_apply, coordinates, Fin.sum_univ_three]
  ring

/-- The inverse pullback acts by a positive boost on Fourier momentum. -/
theorem fourier_change (t : ℝ) (φ : Test 2 n) (p : Config 2 n) :
    (∫ x, SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (lift n t).symm φ x *
      Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * x i j : ℝ) : ℂ))) =
      ∫ x, φ x * Complex.exp (Complex.I * (↑(∑ i, ∑ j, lift n t p i j * x i j : ℝ) : ℂ)) := by
  have hp : MeasurePreserving (lift n t) volume volume :=
    volume_preserving_pi fun _ => Diamond.boost_preserving 0 t
  rw [← hp.integral_comp (lift n t).toHomeomorph.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with x
  change φ ((lift n t).symm (lift n t x)) *
    Complex.exp (Complex.I * (↑(∑ i, ∑ j, p i j * lift n t x i j : ℝ) : ℂ)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply, pairing]

theorem phase (t : ℝ) (p : Config 2 n) (Z : Fin n → Fin 3 → ℂ) :
    (∑ i, ∑ j, (p i j : ℂ) * boost t (Z i) j) =
      ∑ i, ∑ j, (lift n t p i j : ℂ) * Z i j := by
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [boost, lift_apply, coordinates, Fin.sum_univ_three]
  ring

/-- A real rapidity acts geometrically on every point vector for which
the original and transformed arguments lie in the absolute forward tube. -/
theorem real {A : Wick.Euclidean 2} {R : WightmanFamily 2} (P : Wick.Pair A R)
    {Z : Fin n → Fin 3 → ℂ} (hz : Tube.Inside Z) (t : ℝ)
    (ht : Tube.Inside (fun i => boost t (Z i))) :
    Tube.ket P (fun i => boost t (Z i)) = boostUnitary R 0 t (Tube.ket P Z) := by
  unfold Tube.ket
  rw [joint]
  refine UniqueCFT.Modular.Bisognano.joint_congr P _ _ ?_
  intro p hp
  rw [fourier_change, Tube.fourier ht p hp, Tube.fourier hz _ (tail t hp), phase]

end StressTensor.IsingIII.QuarterTurn.Boost
end
