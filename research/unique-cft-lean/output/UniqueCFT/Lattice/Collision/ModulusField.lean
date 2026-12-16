module

public import UniqueCFT.Lattice.Collision.Modulus
import Mathlib.Tactic.Ring

/-!
# Arbitrary exterior tilts

The pointwise modulus is valid for any normalized reweighting by an
exterior spin test. In particular a real external field of either sign
can be used outside the observation-free region.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision.LocalLaw

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open QFTInfra.Foundation IsingI.Harnack Mixing Observation.Gibbs
open scoped Classical

variable {D : Finset Site} {R : ℝ} {V : Set (Point 2)} {p : Test D}

theorem of_weight (hD : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D)
    (hp : ∀ σ, 0 ≤ p σ) (hp1 : ∑ σ, p σ = 1)
    (W : Test D) (hW : ∀ σ, p σ = DSS.mass (coupling (graph D)) 0 σ * W σ)
    (hlocal : ∀ σ τ, (∀ i : ↥D, latticePoint R⁻¹ i.val ∉ V → σ i = τ i) → W σ = W τ) :
    LocalLaw D R V p := by
  refine ⟨hp, hp1, hD, fun o t hbox F G hf hg => ?_⟩
  have hw : SpinLocal (outside D o t) W := by
    intro σ τ he
    refine hlocal σ τ fun i hi => he i (mem_outside.mpr ?_)
    exact le_of_not_gt fun h' => hi (hbox _ h'.le)
  have hpair (U : Test D) : (∑ σ, p σ * (U σ * G σ)) =
      DSS.part (coupling (graph D)) 0 * expectation D (fun σ => U σ * (G σ * W σ)) := by
    rw [expectation, DSS.average, mul_div_cancel₀ _ (DSS.part_pos _ _).ne']
    refine Finset.sum_congr ?_ fun σ _ => ?_
    · congr! 1
    · rw [hW]; ring
  rw [hpair, hpair]
  exact congrArg (_ * ·) (average_project_inside D o t _ _ hf (hg.mul hw)).symm

theorem of_field {h : ↥D → ℝ} (hD : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D)
    (hz : ∀ i : ↥D, latticePoint R⁻¹ i.val ∈ V → h i = 0) :
    LocalLaw D R V (prior (coupling (graph D)) h) := by
  let J := coupling (graph D)
  let W (σ : ↥D → Bool) := Real.exp (∑ i, h i * DSS.sgn (σ i)) / DSS.part J h
  refine of_weight hD (prior_nonneg _ _) (prior_sum _ _) W ?_ ?_
  · intro σ
    have he := DSS.mass_field_add J 0 h σ
    rw [zero_add] at he
    unfold W J at *
    rw [prior, he, mul_div_assoc]
  · intro σ τ he
    have hsum : (∑ i, h i * DSS.sgn (σ i)) = ∑ i, h i * DSS.sgn (τ i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : latticePoint R⁻¹ i.val ∈ V
      · simp [hz i hi]
      · rw [he i hi]
    unfold W
    rw [hsum]

end UniqueCFT.Lattice.Collision.LocalLaw
end
