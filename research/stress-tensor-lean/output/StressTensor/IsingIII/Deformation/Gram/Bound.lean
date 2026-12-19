module

public import StressTensor.IsingIII.Score.Gram
import StressTensor.Ward.Domination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! A comparison of magnetic tests passes from the lattice to the
continuum even when their supports overlap. Bounding the two crossing
products then controls an entire covariance entry. -/

@[expose] public section
namespace StressTensor.IsingIII.Deformation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ B : ℝ} {f g u w F G : RealTest}

/-- An absolute envelope on each smearing bounds the magnetic pairing.
No separation of the tests is needed. -/
theorem pair_envelope (h : IsMagneticCFTLimit ν z μ R Δ)
    (hf : ∀ y, |f y| ≤ B * F y) (hg : ∀ y, |g y| ≤ B * G y) :
    |mixedMoment μ ![f,g]| ≤ B ^ 2 * mixedMoment μ ![F,G] := by
  have he : mixedMoment μ ![B • F, B • G] = B ^ 2 * mixedMoment μ ![F,G] := by
    simp only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      map_smul, smul_eq_mul]
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [← he]
  refine le_of_tendsto_of_tendsto (h.1.2 2 ![f,g]).2.2.abs
    (h.1.2 2 ![B • F, B • G]).2.2 ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  refine Ward.compare_moment ν ha (z a) ?_
  intro i y
  fin_cases i
  · exact hf y
  · exact hg y

private theorem product_bound {a b c : ℝ} (ha : |a| ≤ c) (hb : |b| ≤ c) : a * b ≤ c ^ 2 := by
  rw [sq]
  refine (le_abs_self (a * b)).trans ?_
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

/-- The two windows at a given center may be different functions. The
corresponding two-point pairing of their envelopes suffices. -/
theorem gram_le_envelope (h : IsMagneticCFTLimit ν z μ R Δ) (r : ℝ)
    (hne : f ≠ 0 ∧ g ≠ 0) (hne' : u ≠ 0 ∧ w ≠ 0)
    (hf : ∀ y, 0 ≤ f y ∧ f y ≤ B * F y) (hg : ∀ y, 0 ≤ g y ∧ g y ≤ B * F y)
    (hu : ∀ y, 0 ≤ u y ∧ u y ≤ B * G y) (hw : ∀ y, 0 ≤ w y ∧ w y ≤ B * G y) :
    r ^ 2 * Score.gram μ f g u w ≤ 2 * (B ^ 2 * (r * mixedMoment μ ![F,G])) ^ 2 := by
  have h₄ := Score.gram_le_crossing h.2.1.negative
    ⟨hne.1, fun y => (hf y).1⟩ ⟨hne.2, fun y => (hg y).1⟩
    ⟨hne'.1, fun y => (hu y).1⟩ ⟨hne'.2, fun y => (hw y).1⟩
  have he {a A : RealTest} (ha : ∀ y, 0 ≤ a y ∧ a y ≤ B * A y) (y : Point 2) :
      |a y| ≤ B * A y := (abs_of_nonneg (ha y).1).trans_le (ha y).2
  have h₁ := product_bound (pair_envelope h (he hf) (he hu)) (pair_envelope h (he hg) (he hw))
  have h₂ := product_bound (pair_envelope h (he hf) (he hw)) (pair_envelope h (he hg) (he hu))
  exact (mul_le_mul_of_nonneg_left (h₄.trans (add_le_add h₁ h₂)) (sq_nonneg r)).trans_eq (by ring)

end StressTensor.IsingIII.Deformation
