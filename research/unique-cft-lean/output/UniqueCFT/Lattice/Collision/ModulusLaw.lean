module

public import UniqueCFT.Lattice.Collision.Bound
import Mathlib.Tactic.Ring

/-!
# Local spin laws and products of separated projections

A law may have arbitrary exterior observations. Inside each field-free
cube, replacing a factor by its zero-field boundary prediction preserves
pairings with outside readings. Disjoint interiors allow all factors
to be replaced at the same time.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Lattice.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open QFTInfra.Foundation Mixing Overlap
open scoped Classical

/-- The finite conditional law agrees with zero-field prediction inside
every cube contained in the physical observation-free region. -/
structure LocalLaw (D : Finset Site) (R : ℝ) (V : Set (Point 2)) (p : Test D) : Prop where
  nonneg : ∀ σ, 0 ≤ p σ
  total : ∑ σ, p σ = 1
  full : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D
  replace : ∀ (o : Site) (t : ℕ),
    (∀ i, latticeRadius (i - o) ≤ t → latticePoint R⁻¹ i ∈ V) →
    ∀ F G : Test D, SpinLocal (inside D o t) F → SpinLocal (outside D o t) G →
      (∑ σ, p σ * (F σ * G σ)) = ∑ σ, p σ * (predict D o t F σ * G σ)

variable {D : Finset Site} {R : ℝ} {V : Set (Point 2)} {p : Test D}

namespace LocalLaw

theorem exterior {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℝ B]
    {a : ↥D → B} (b : B) (hD : ∀ i : Site, latticePoint R⁻¹ i ∈ V → i ∈ D)
    (ha : ∀ i : ↥D, latticePoint R⁻¹ i.val ∈ V → a i = 0) :
    LocalLaw D R V (exteriorPrior a b) := by
  refine ⟨exteriorPrior_nonneg _ _, exteriorPrior_sum _ _, hD, ?_⟩
  intro o t hbox F G hf hg
  have hs : Silent a o t := fun i hi => ha i (hbox _ hi.le)
  let ξ : (↥D → Bool) → Unit → ℝ := fun _ _ => 1
  let x : Fin 0 → Unit := fun _ => ()
  have he (U : Test D) :
      (∑ σ, exteriorPrior a b σ * (U σ * G σ)) =
        expectation D (fun σ => U σ * (G σ * environment a b ξ x σ)) := by
    simpa only [weightedMoment, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mul_assoc]
      using weightedMoment_eq_expectation a b ξ x (fun σ => U σ * G σ)
  rw [he, he]
  exact (average_project_inside D o t _ _ hf
    (hg.mul (environment_local hs b (fun _ => fun _ _ _ => rfl)))).symm

variable (h : LocalLaw D R V p) {n t : ℕ} {c : Fin n → Site}
    {F : Fin n → Test D}

include h

theorem abs_mean {G : Test D} {C : ℝ} (hg : ∀ σ, |G σ| ≤ C) :
    |∑ σ, p σ * G σ| ≤ C := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ σ, p σ * C := Finset.sum_le_sum fun σ _ => by
      rw [abs_mul, abs_of_nonneg (h.nonneg σ)]
      exact mul_le_mul_of_nonneg_left (hg σ) (h.nonneg σ)
    _ = C := by rw [← Finset.sum_mul, h.total, one_mul]

/-- Replace one selected factor in the presence of all the others. -/
private theorem replace_one (i : Fin n)
    (hbox : ∀ x, latticeRadius (x - c i) ≤ t → latticePoint R⁻¹ x ∈ V)
    (hsep : ∀ j, j ≠ i → inside D (c j) t ⊆ outside D (c i) t)
    (hf : ∀ j, SpinLocal (inside D (c j) t) (F j)) :
    (∑ σ, p σ * ∏ j, F j σ) =
      ∑ σ, p σ * (predict D (c i) t (F i) σ * ∏ j ∈ Finset.univ.erase i, F j σ) := by
  have hg : SpinLocal (outside D (c i) t)
      (fun σ => ∏ j ∈ Finset.univ.erase i, F j σ) := by
    intro σ τ he
    exact Finset.prod_congr rfl fun j hj => ((hf j).mono
      (hsep j (Finset.mem_erase.mp hj).1)) σ τ he
  rw [← h.replace _ _ hbox _ _ (hf i) hg]
  exact Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_prod_erase _ (fun j => F j σ) (Finset.mem_univ i)]

/-- Simultaneous boundary replacement for every fixed collection of
small cubes with disjoint interiors. -/
theorem replace_product (hbox : ∀ i x, latticeRadius (x - c i) ≤ t → latticePoint R⁻¹ x ∈ V)
    (hsep : ∀ i j, j ≠ i → inside D (c j) t ⊆ outside D (c i) t)
    (hf : ∀ j, SpinLocal (inside D (c j) t) (F j)) :
    (∑ σ, p σ * ∏ j, F j σ) = ∑ σ, p σ * ∏ j, predict D (c j) t (F j) σ := by
  let U (S : Finset (Fin n)) (i : Fin n) : Test D :=
    if i ∈ S then predict D (c i) t (F i) else F i
  have hl (S : Finset (Fin n)) (i : Fin n) : SpinLocal (inside D (c i) t) (U S i) := by
    unfold U
    split
    · exact predict_local _ _ _ _
    · exact hf _
  have he (S : Finset (Fin n)) :
      (∑ σ, p σ * ∏ j, F j σ) = ∑ σ, p σ * ∏ j, U S j σ := by
    induction S using Finset.induction_on with
    | empty => simp [U]
    | @insert i S hi ih =>
      rw [ih, h.replace_one i (hbox i) (hsep i) (hl S)]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← Finset.mul_prod_erase _ (fun j => U (insert i S) j σ) (Finset.mem_univ i)]
      have hi₁ : U S i = F i := ite_eq_right hi
      have hi₂ : U (insert i S) i = predict D (c i) t (F i) := ite_eq_left (by simp)
      rw [hi₁, hi₂]
      congr 2
      refine Finset.prod_congr rfl fun j hj => ?_
      simp [U, (Finset.mem_erase.mp hj).1]
  simpa only [U, Finset.mem_univ, ite_true] using he Finset.univ

end LocalLaw
end UniqueCFT.Lattice.Collision
end
