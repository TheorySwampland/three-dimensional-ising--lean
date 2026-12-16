module

public import UniqueCFT.Entropy.Planar.Matrix.Definition
public import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Tactic.Linarith

/-! Finite pieces of a partial permutation of the matrix coordinates
are contractions. Diagonal columns determine any bounded operator. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open Filter
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : VonNeumannAlgebra H}

/-- A partial isometry has norm at most one, including the zero case. -/
theorem norm_of_partial {a : Op H} (he : a * star a * a = a) : ‖a‖ ≤ 1 := by
  have hp : IsStarProjection (star a * a) := by
    refine isStarProjection_iff'.mpr ⟨?_, by rw [star_mul, star_star]⟩
    rw [mul_assoc, ← mul_assoc a, he]
  have hn := hp.norm_le
  have heq : ‖star a * a‖ = ‖a‖ * ‖a‖ := CStarRing.norm_star_mul_self
  rw [heq] at hn
  nlinarith [norm_nonneg a]

namespace CountableUnits

variable (d : CountableUnits S)

theorem norm_unit (i j : ℕ) : ‖d.e i j‖ ≤ 1 := by
  apply norm_of_partial
  simp only [d.star_unit, d.mul_unit, ite_true]

theorem ext {a b : Op H} (h : ∀ i, a * d.e i i = b * d.e i i) : a = b := by
  apply ContinuousLinearMap.ext
  intro x
  have ha := (a.continuous.tendsto _).comp (d.total x)
  have hb := (b.continuous.tendsto _).comp (d.total x)
  refine tendsto_nhds_unique (ha.congr ?_) hb
  intro n
  change (a * (∑ i ∈ Finset.range n, d.e i i)) x = (b * (∑ i ∈ Finset.range n, d.e i i)) x
  simp only [Finset.mul_sum, h]

variable {ι : Type*}

theorem partial_mul (f g k : ι → ℕ) (hg : Function.Injective g) (s : Finset ι) :
    (∑ i ∈ s, d.e (f i) (g i)) * (∑ i ∈ s, d.e (g i) (k i)) =
      ∑ i ∈ s, d.e (f i) (k i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi, d.mul_unit, ite_eq_left rfl]
  intro j _ hj
  rw [d.mul_unit, ite_eq_right (hg.ne hj.symm)]

theorem partial_star (f g : ι → ℕ) (s : Finset ι) :
    star (∑ i ∈ s, d.e (f i) (g i)) = ∑ i ∈ s, d.e (g i) (f i) := by
  simp only [star_sum, d.star_unit]

theorem norm_partial {f g : ι → ℕ} (hf : Function.Injective f) (hg : Function.Injective g)
    (s : Finset ι) : ‖∑ i ∈ s, d.e (f i) (g i)‖ ≤ 1 := by
  apply norm_of_partial
  rw [d.partial_star, d.partial_mul _ _ _ hg, d.partial_mul _ _ _ hf]

end CountableUnits
end UniqueCFT.Entropy.Planar
end
