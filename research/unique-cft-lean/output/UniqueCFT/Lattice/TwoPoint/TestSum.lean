module

public import UniqueCFT.Field.TestWindow
public import NonzeroQFT.SelectionInput
import NonzeroQFT.Magnetization
import NonzeroQFT.OSCutoffProduct
import NonzeroQFT.OSTensorPower
import NonzeroQFT.OSGrowth
import NonzeroQFT.SelectionGibbs

/-! Real lattice expansion of a product moment and the comparison of an
average with individual sampled correlations on the same support. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinCorrelation cutoffSpinCorrelation hasSum_cutoffSpinCorrelation cutoffJointMoment_eq_mixedMoment
   exists_realTensor summable_norm_joint_latticePoint isMagnetizationAtMesh NormalizationProbe)

variable {n : ℕ}

/-- The ordered lattice moment without the volume per insertion. Repeated
lattice sites are allowed. -/
def spinMomentDensity (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (z : Fin n → Site) : ℝ :=
  (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) / normalization ν p a ^ n

/-- For two insertions the density depends only on their displacement. -/
theorem spinMomentDensity_two (ν : CriticalState) (p : NormalizationTest) (a : ℝ)
    (z : Fin 2 → Site) :
    spinMomentDensity ν p a z = spinCorrelation ν (z 1 - z 0) / normalization ν p a ^ 2 := by
  have h (y x : Site) :
      (∫ σ, spinValue σ y * spinValue σ x ∂ν.val.toMeasure) = spinCorrelation ν (x - y) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState.correlate ν y x
  simp only [spinMomentDensity, Fin.prod_univ_two, h]

/-- Physical location of an ordered tuple of sites at mesh a. -/
def sampleTuple (a : ℝ) (z : Fin n → Site) : Config 2 n := fun i => latticePoint a (z i)

/-- Real product weights are summable, and averaging the lattice density
against those same weights yields the mixed moment exactly. -/
theorem lattice_product_sum (ν : CriticalState) (p : NormalizationTest) {a : ℝ}
    (ha : 0 < a) (f : Fin n → RealTest) :
    Summable (fun z : Fin n → Site => a ^ (3 * n) * productWeight f (sampleTuple a z)) ∧
    HasSum (fun z : Fin n → Site =>
      (a ^ (3 * n) * productWeight f (sampleTuple a z)) * spinMomentDensity ν p a z)
      (mixedMoment (normalizedFieldLaw ν p a) f) := by
  let p' : NormalizationProbe := ⟨p.test, p.nonnegative, p.nonzero⟩
  obtain ⟨t, ht⟩ := exists_realTensor n f
  have hsamp := summable_norm_joint_latticePoint ha n t
  change Summable (fun z : Fin n → Site => ‖t (fun i => latticePoint a (z i))‖) at hsamp
  have hreal (z : Fin n → Site) :
      t (fun i => latticePoint a (z i)) = (productWeight f (sampleTuple a z) : ℂ) := ht _
  have hs : Summable (fun z : Fin n → Site => productWeight f (sampleTuple a z)) := by
    apply Summable.of_norm
    simpa only [hreal, Complex.norm_real] using hsamp
  refine ⟨hs.mul_left _, ?_⟩
  have hp := (hasSum_cutoffSpinCorrelation ν.val p' a t hsamp).mapL Complex.reCLM
  rw [cutoffJointMoment_eq_mixedMoment ν.val p' (isMagnetizationAtMesh ha) f t ht] at hp
  change HasSum _
    ((ConstructiveQFT.Model.Ising3D.ScalingLimit.mixedMoment
      (ConstructiveQFT.Model.Ising3D.ScalingLimit.probeFieldLaw ν.val p' a) f : ℂ).re) at hp
  rw [Complex.ofReal_re] at hp
  refine hp.congr_fun ?_
  intro z
  symm
  change ((cutoffSpinCorrelation ν.val p' a z : ℂ) * t (fun i => latticePoint a (z i))).re = _
  rw [hreal, ← Complex.ofReal_mul, Complex.ofReal_re]
  change ((normalization ν p a)⁻¹ * a ^ 3) ^ n *
    (∫ σ, ∏ i, spinValue σ (z i) ∂ν.val.toMeasure) * _ = _
  rw [spinMomentDensity, div_eq_mul_inv, mul_pow, inv_pow, ← pow_mul]
  ring

/-- A strict upper bound for a weighted sum, relative to its mass, is
witnessed by at least one sample with positive weight. -/
theorem exists_lt_of_weighted_sum_lt {ι : Type*} {w g : ι → ℝ} {m c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hg : HasSum (fun i => w i * g i) m)
    (h : m < c * ∑' i, w i) : ∃ i, 0 < w i ∧ g i < c := by
  by_contra! hneg
  apply h.not_ge
  refine le_of_tendsto_of_tendsto' (hs.hasSum.mul_left c) hg ?_
  intro A
  apply Finset.sum_le_sum
  intro i _
  rw [mul_comm c]
  rcases (hw i).eq_or_lt with hi | hi
  · simp [← hi]
  · exact mul_le_mul_of_nonneg_left (hneg i hi) (hw i)

/-- A strict lower bound for a weighted sum is likewise witnessed by
at least one sample with positive weight. -/
theorem exists_gt_of_lt_weighted_sum {ι : Type*} {w g : ι → ℝ} {m c : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hs : Summable w) (hg : HasSum (fun i => w i * g i) m)
    (h : c * (∑' i, w i) < m) : ∃ i, 0 < w i ∧ c < g i := by
  have hg' : HasSum (fun i => w i * (-g i)) (-m) := by simpa only [mul_neg] using hg.neg
  obtain ⟨i, hi, hi'⟩ := exists_lt_of_weighted_sum_lt (c := -c) hw hs hg' (by
    rw [neg_mul]
    exact neg_lt_neg h)
  exact ⟨i, hi, neg_lt_neg_iff.mp hi'⟩

end UniqueCFT
end
