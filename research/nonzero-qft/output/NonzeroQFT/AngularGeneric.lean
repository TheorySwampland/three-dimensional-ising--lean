module

public import NonzeroQFT.AngularVolume

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.MeasureTheory.Measure.Haar.Disintegration

/-! The generic configurations used for gluing the angular orbits. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom Filter MeasureTheory Polynomial

/-- The dot product of two insertion displacements projected onto coordinates `i, j`. -/
def projectedDisplacementDot {n : ℕ} (i j : Fin 3) (x : Config 2 n) (a b c d : Fin n) : ℝ :=
  (x a i - x b i) * (x c i - x d i) + (x a j - x b j) * (x c j - x d j)

/-- No two projected pair displacements are orthogonal. Allowing a pair to be used
twice also requires each projected displacement to be nonzero. -/
def GenericProjectedConfig {n : ℕ} (i j : Fin 3) (x : Config 2 n) : Prop :=
  ∀ a b c d : Fin n, a ≠ b → c ≠ d → projectedDisplacementDot i j x a b c d ≠ 0

/-- A generic plane configuration has nonzero projected displacement for each pair. -/
theorem GenericProjectedConfig.projection_nonzero {n : ℕ} {i j : Fin 3} {x : Config 2 n}
    (h : GenericProjectedConfig i j x) {a b : Fin n} (hab : a ≠ b) :
    x a i ≠ x b i ∨ x a j ≠ x b j := by
  by_contra! hz
  exact h a b a b hab hab (by simp [projectedDisplacementDot, hz.1, hz.2])

private theorem ae_projectedDisplacementDot_ne {n : ℕ} (i j : Fin 3) (hij : i ≠ j)
    {a b c d : Fin n} (hab : a ≠ b) (hcd : c ≠ d) :
    ∀ᵐ x : Config 2 n ∂volume, projectedDisplacementDot i j x a b c d ≠ 0 := by
  let v : Config 2 n := fun k => (k.val : ℝ) • Pi.single i 1
  let L : ℝ →ₗ[ℝ] Config 2 n := LinearMap.id.smulRight v
  refine ae_mem_of_ae_add_linearMap_mem L volume volume
    (s := {x : Config 2 n | projectedDisplacementDot i j x a b c d ≠ 0}) ?_ ?_
  · exact (isClosed_eq (by unfold projectedDisplacementDot; fun_prop)
      continuous_const).isOpen_compl.measurableSet
  · intro x
    let s : ℝ := (a.val : ℝ) - b.val
    let t : ℝ := (c.val : ℝ) - d.val
    let A : ℝ := x a i - x b i
    let B : ℝ := x c i - x d i
    let D : ℝ := (x a j - x b j) * (x c j - x d j)
    let P : Polynomial ℝ :=
      C (s * t) * X ^ 2 + C (s * B + A * t) * X + C (A * B + D)
    have hs : s ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hab))
    have ht : t ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (Fin.val_ne_of_ne hcd))
    have hcoeff : P.coeff 2 = s * t := by
      simp only [P, coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C]
      norm_num
    have hP : P ≠ 0 := by
      intro h
      have hst := mul_ne_zero hs ht
      exact hst (by simpa [h] using hcoeff.symm)
    have hroots : ∀ᵐ r : ℝ ∂volume, ¬ P.IsRoot r := by
      rw [ae_iff]
      simpa only [not_not] using (finite_setOfPred_isRoot hP).measure_zero volume
    filter_upwards [hroots] with r hr
    change projectedDisplacementDot i j (x + L r) a b c d ≠ 0
    have heval : P.eval r = projectedDisplacementDot i j (x + L r) a b c d := by
      simp [P, s, t, A, B, D, projectedDisplacementDot, L, v, Pi.single_eq_of_ne hij.symm]
      ring
    simpa only [Polynomial.IsRoot, heval] using hr

/-- The generic locus in a coordinate plane from `rotation-audit.md`, §8.3, has full
Lebesgue measure. Along lines moving each label by a distinct speed in one
coordinate, each exceptional equation has finitely many roots. -/
theorem ae_genericProjectedConfig (n : ℕ) (i j : Fin 3) (hij : i ≠ j) :
    ∀ᵐ x : Config 2 n ∂volume, GenericProjectedConfig i j x := by
  unfold GenericProjectedConfig
  simp only [ae_all_iff]
  intro a b c d hab hcd
  exact ae_projectedDisplacementDot_ne i j hij hab hcd

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
