module

public import UniqueCFT.Lattice.Mixing.Covariance
public import UniqueCFT.Lattice.Contact.Observed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Prediction from a finite spin boundary

Boundary prediction is an actual finite conditional average. It preserves
the pairing across a separating surface and converts a relative covariance
bound to a uniform estimate on the centered prediction.
-/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Contact

variable {V : Type*} [Fintype V] (J : V → V → ℝ)
  (S T : Finset V) (F H : (V → Bool) → ℝ)

/-- Conditional expectation of a spin test given all spins on `T`. -/
def project (σ : V → Bool) : ℝ :=
  observed J T (fun x : ↥T => σ x.val) F /
    observed J T (fun x : ↥T => σ x.val) (fun _ => 1)

lemma project_local : SpinLocal T (project J T F) := by
  intro σ τ he
  have he' : (fun x : ↥T => σ x.val) = (fun x : ↥T => τ x.val) :=
    funext fun x => he x.val x.property
  unfold project
  rw [he']

lemma observed_project_mul (η : ↥T → Bool) :
    observed J T η (fun σ => project J T F σ * H σ) =
      observed J T η F / observed J T η (fun _ => 1) * observed J T η H := by
  unfold observed
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split
  · next he =>
    dsimp only [project]
    rw [he, mul_left_comm]
    rfl
  · rw [mul_zero]

lemma average_project :
    DSS.average J 0 (project J T F) = DSS.average J 0 F := by
  unfold DSS.average
  rw [← sum_observed J T, ← sum_observed J T F]
  congr 1
  refine Finset.sum_congr rfl fun η _ => ?_
  simpa only [mul_one, div_mul_cancel₀ _ (observed_pos J T η).ne'] using
    observed_project_mul J T F (fun _ => 1) η

/-- The projection leaves all pairings with exterior tests unchanged. -/
lemma average_project_mul (hTS : T ⊆ S)
    (hcut : ∀ x ∈ S, x ∉ T → ∀ y, y ∉ S → J x y = 0 ∧ J y x = 0)
    (hF : SpinLocal S F)
    (hH : ∀ σ τ, (∀ v, v ∉ S ∨ v ∈ T → σ v = τ v) → H σ = H τ) :
    DSS.average J 0 (fun σ => project J T F σ * H σ) =
      DSS.average J 0 (fun σ => F σ * H σ) := by
  unfold DSS.average
  rw [← sum_observed J T, ← sum_observed J T (fun σ => F σ * H σ)]
  congr 1
  refine Finset.sum_congr rfl fun η _ => ?_
  rw [observed_project_mul, div_mul_eq_mul_div, div_eq_iff (observed_pos J T η).ne']
  exact (observed_product (J := J) S T hTS hcut F H hF hH η).symm

/-- A test for one specified value of the whole boundary. -/
def patternTest (η : ↥T → Bool) (σ : V → Bool) : ℝ :=
  if (fun x : ↥T => σ x.val) = η then 1 else 0

omit [Fintype V] in
lemma patternTest_local (η : ↥T → Bool) : SpinLocal T (patternTest T η) := by
  intro σ τ he
  unfold patternTest
  rw [show (fun x : ↥T => σ x.val) = (fun x : ↥T => τ x.val) from
    funext fun x => he x.val x.property]

lemma average_patternTest (η : ↥T → Bool) :
    DSS.average J 0 (patternTest T η) =
      observed J T η (fun _ => 1) / DSS.part J 0 := by
  simp only [DSS.average, patternTest, observed, mul_ite, mul_one, mul_zero]

lemma project_eq (σ : V → Bool) :
    project J T F σ =
      DSS.average J 0 (fun τ => F τ * patternTest T (fun x : ↥T => σ x.val) τ) /
        DSS.average J 0 (patternTest T (fun x : ↥T => σ x.val)) := by
  rw [average_patternTest, DSS.average, div_div_div_cancel_right₀ (DSS.part_pos J 0).ne']
  simp only [project, patternTest, observed, mul_ite, mul_one, mul_zero]

/-- Testing relative mixing against a boundary atom gives a uniform prediction
estimate. No sign or centering assumption on the interior test is needed. -/
lemma project_gap {C : ℝ}
    (h : ∀ G, SpinLocal T G →
      |DSS.average J 0 (fun σ => F σ * G σ) - DSS.average J 0 F * DSS.average J 0 G| ≤
        C * DSS.average J 0 (fun σ => |F σ|) * DSS.average J 0 (fun σ => |G σ|))
    (σ : V → Bool) :
    |project J T F σ - DSS.average J 0 F| ≤ C * DSS.average J 0 (fun τ => |F τ|) := by
  let η : ↥T → Bool := fun x => σ x.val
  have hp : 0 < DSS.average J 0 (patternTest T η) := by
    rw [average_patternTest]
    exact div_pos (observed_pos _ _ _) (DSS.part_pos _ _)
  have habs : ∀ τ, |patternTest T η τ| = patternTest T η τ := by
    intro τ
    unfold patternTest
    split <;> simp
  have hh := h _ (patternTest_local T η)
  simp only [habs] at hh
  rw [project_eq, div_sub' hp.ne', abs_div, abs_of_pos hp, div_le_iff₀ hp,
    mul_comm (DSS.average J 0 (patternTest T η))]
  exact hh

lemma project_bound_of_crossRatio {C : ℝ} (h : CrossRatioBound (blockWeight J 0 S T) C)
    (hc : 1 ≤ C) (lF : SpinLocal S F) (σ : V → Bool) :
    |project J T F σ| ≤ C * DSS.average J 0 (fun τ => |F τ|) := by
  have hgap := project_gap J T F (fun _ lG => covariance_of_crossRatio h hc lF lG) σ
  have habs := abs_average_le J 0 F
  have ht := abs_add_le (project J T F σ - DSS.average J 0 F) (DSS.average J 0 F)
  rw [sub_add_cancel] at ht
  linarith only [hgap, habs, ht]

end UniqueCFT.Mixing

end
