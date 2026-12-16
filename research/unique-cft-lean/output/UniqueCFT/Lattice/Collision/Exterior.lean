module

public import UniqueCFT.Lattice.Collision.Triple
public import UniqueCFT.Observation.Collision.Bound
public import UniqueCFT.Lattice.Overlap.Near
import Mathlib.Tactic.Ring

/-!
# Reusing a zero-field prediction after the exterior report

At a fixed exterior report the likelihood is an exterior spin test.
It can be multiplied into the remaining signal factors before the
boundary prediction identity is applied. This step does not need
orthogonality of the report directions.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open IsingI.Harnack Mixing Contact Observation Observation.Gibbs Observation.Mixture
open Overlap Observation.Gaussian
open scoped Classical

variable {B X : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {D : Finset Site} {o : Site} {R : ℕ} {a : ↥D → B}

/-- No Gaussian direction is read in the strict interior. -/
def Silent (a : ↥D → B) (o : Site) (R : ℕ) : Prop :=
  ∀ i, latticeRadius (i.val - o) < R → a i = 0

omit [InnerProductSpace ℝ B] in
theorem Silent.mono (h : Silent a o R) {z : Site} {r : ℕ}
    (hsub : latticeRadius (z - o) + r ≤ R) : Silent a z r := by
  intro i hi
  apply h i
  have htri := radius_triangle i.val z o
  omega

theorem Silent.linear_eq (h : Silent a o R) {σ τ : ↥D → Bool}
    (he : ∀ i ∈ outside D o R, σ i = τ i) :
    Signal.linear a (spin id) σ = Signal.linear a (spin id) τ := by
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : latticeRadius (i.val - o) < R
  · simp [h i hi]
  · simp only [spin, id_eq, he i (mem_outside.mpr (le_of_not_gt hi))]

private theorem prior_pair {V : Type*} [Fintype V] [DecidableEq V] (J : V → V → ℝ)
    (F G : (V → Bool) → ℝ) :
    DSS.average J 0 (fun σ => F σ * G σ) = ∑ σ, prior J 0 σ * F σ * G σ := by
  rw [DSS.average, Finset.sum_div]
  refine Finset.sum_congr ?_ fun σ _ => ?_
  · congr! 1
  · rw [prior]
    ring

variable {ξ : (↥D → Bool) → X → ℝ} {m : ℕ}

/-- Exterior likelihood times the labels that have not been removed. -/
def environment (a : ↥D → B) (b : B) (ξ : (↥D → Bool) → X → ℝ)
    (x : Fin m → X) (σ : ↥D → Bool) : ℝ :=
  kernel (Signal.linear a (spin id) σ) b /
    density (gridPrior D) (Signal.linear a (spin id)) b * ∏ i, ξ σ (x i)

theorem environment_local (h : Silent a o R) (b : B) {x : Fin m → X}
    (hx : ∀ i, SpinLocal (outside D o R) (fun σ => ξ σ (x i))) :
    SpinLocal (outside D o R) (environment a b ξ x) := by
  intro σ τ he
  rw [environment, environment, h.linear_eq he]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i _ => hx i σ τ he)

theorem weightedMoment_eq_expectation (a : ↥D → B) (b : B) (ξ : (↥D → Bool) → X → ℝ)
    (x : Fin m → X) (F : Test D) :
    weightedMoment (exteriorPrior a b) F ξ x =
      expectation D (fun σ => F σ * environment a b ξ x σ) := by
  rw [expectation, prior_pair]
  refine Finset.sum_congr rfl fun σ _ => ?_
  unfold exteriorPrior posterior environment gridPrior
  ring

variable [PseudoMetricSpace X] {z : X} {r M : ℝ} {F : Test D}

/-- All sites read by a physically exterior label lie outside the
selected lattice cube. -/
def ReadsOutside (ξ : (↥D → Bool) → X → ℝ) (z : X) (r : ℝ) (o : Site) (R : ℕ) : Prop :=
  ∀ y, r ≤ dist z y → SpinLocal (outside D o R) (fun σ => ξ σ y)

theorem prediction_of_boundary (ha : Silent a o R) (hx : ReadsOutside ξ z r o R)
    (hf : SpinLocal (inside D o R) F) (h : ∀ σ, |predict D o R F σ| ≤ M) :
    Observation.Collision.Prediction (exteriorPrior a) ξ z r F M := by
  refine ⟨predict D o R F, h, fun b m x hfar => ?_⟩
  rw [weightedMoment_eq_expectation, weightedMoment_eq_expectation]
  exact (average_project_inside D o R F _ hf
    (environment_local ha b (fun i => hx _ (hfar i)))).symm

end UniqueCFT.Lattice.Collision
end
