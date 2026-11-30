module

public import NonzeroQFT.SelectionVariance
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-! Variance comparison of a translated block with the compact normalization probe. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory
open scoped BigOperators

/-- A finite translated spin block is a continuous real observable on the compact
spin configuration space. -/
theorem continuous_weighted_block (B : Finset Site) (d : Site) (w : Site → ℝ) :
    Continuous (fun σ : SpinConfiguration => ∑ x ∈ B, w x * spinValue σ (d + x)) := by
  apply continuous_finsetSum
  intro x _
  exact continuous_const.mul ((continuous_of_discreteTopology (f := fun b : Bool =>
    if b then (1 : ℝ) else -1)).comp (continuous_apply (d + x)))

/-- A block on the probe plateau can be translated arbitrarily. Its weighted spin
sum in probe units has L² norm bounded by the largest absolute site weight. -/
theorem CriticalState.lpNorm_translated_block (ν : CriticalState)
    (N : ℕ) (hN : 0 < N) (hm : IsMagnetizationAtMesh (N : ℝ)⁻¹)
    (B : Finset Site) (hp : ∀ y ∈ B, selectionProbe.test (latticePoint (N : ℝ)⁻¹ y) = 1)
    (d : Site) (w : Site → ℝ) {D : ℝ} (hD : 0 ≤ D) (hw : ∀ y ∈ B, |w y| ≤ D) :
    lpNorm (fun σ => ((normalization ν selectionProbe (N : ℝ)⁻¹)⁻¹ * ((N : ℝ)⁻¹)^3) *
      ∑ y ∈ B, w y * spinValue σ (d + y)) 2 ν.val.toMeasure ≤ D := by
  classical
  let a := (N : ℝ)⁻¹
  let z := normalization ν selectionProbe a
  let p := fun x => selectionProbe.test (latticePoint a x)
  let C := box (N / 2)
  let W (σ : SpinConfiguration) := ∑ x ∈ B, w x * spinValue σ (d + x)
  have hz : 0 < z := (ν.selectionProbe_variance N hN hm).1
  have hsub : B ⊆ C := fun x hx =>
    selectionProbe_lattice_support N hN x ((hp x hx).trans_ne one_ne_zero)
  have hsupp : ∀ x ∉ C, selectionProbe.test (latticePoint a x) = 0 :=
    fun x hx => not_ne_iff.mp fun h => hx (selectionProbe_lattice_support N hN x h)
  have hvar : z^2 = a^6 * ∑ x ∈ C, ∑ y ∈ C, p x * p y * spinCorrelation ν (y - x) := by
    change Real.sqrt _ ^ 2 = _
    rw [Real.sq_sqrt (integral_nonneg fun _ => sq_nonneg _)]
    simpa only [pow_two] using integral_rawMagnetization_mul_eq_sum hm _ ν.correlate C C hsupp hsupp
  have hsq : (∫ σ, W σ ^ 2 ∂ν.val.toMeasure) =
      ∑ x ∈ B, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x) := by
    simpa only [W, pow_two, add_sub_add_right_eq_sub, add_comm d] using
      integral_finset_spin_mul ν.val B B w w d d _ ν.correlate
  have hterm (x y : Site) : 0 ≤ p x * p y * spinCorrelation ν (y - x) :=
    mul_nonneg (mul_nonneg (selectionProbe.nonnegative _) (selectionProbe.nonnegative _)) (ν.spinCorrelation_nonneg _)
  have hsum : (∑ x ∈ B, ∑ y ∈ B, w x * w y * spinCorrelation ν (y - x)) ≤
      D^2 * ∑ x ∈ C, ∑ y ∈ C, p x * p y * spinCorrelation ν (y - x) := by
    calc
      _ ≤ ∑ x ∈ B, ∑ y ∈ B, D^2 * (p x * p y * spinCorrelation ν (y - x)) := by
        apply Finset.sum_le_sum
        intro x hx
        apply Finset.sum_le_sum
        intro y hy
        have hxy : w x * w y ≤ D^2 := calc
          _ ≤ |w x| * |w y| := (le_abs_self _).trans_eq (abs_mul ..)
          _ ≤ D * D := mul_le_mul (hw x hx) (hw y hy) (abs_nonneg _) hD
          _ = D^2 := (sq _).symm
        have hpx : p x = 1 := hp x hx
        have hpy : p y = 1 := hp y hy
        simpa only [hpx, hpy, one_mul] using
          mul_le_mul_of_nonneg_right hxy (ν.spinCorrelation_nonneg (y - x))
      _ ≤ ∑ x ∈ C, ∑ y ∈ C, D^2 * (p x * p y * spinCorrelation ν (y - x)) := by
        have hn (x y : Site) := mul_nonneg (sq_nonneg D) (hterm x y)
        apply le_trans (Finset.sum_le_sum (fun x (_ : x ∈ B) =>
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hn x y)))
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => Finset.sum_nonneg (fun y _ => hn x y))
      _ = _ := by simp only [Finset.mul_sum]
  have hprob : (∫ σ, ((z⁻¹ * a^3) * W σ)^2 ∂ν.val.toMeasure) ≤ D^2 := by
    simp only [mul_pow, integral_const_mul]
    rw [hsq]
    calc
      _ ≤ (z⁻¹^2 * (a^3)^2) * (D^2 * ∑ x ∈ C, ∑ y ∈ C,
          p x * p y * spinCorrelation ν (y - x)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = z⁻¹^2 * D^2 * z^2 := by rw [hvar]; ring
      _ = _ := by field_simp
  let F (σ : SpinConfiguration) := (z⁻¹ * a^3) * W σ
  have hc : Continuous F := continuous_const.mul (continuous_weighted_block B d w)
  change lpNorm F 2 ν.val.toMeasure ≤ D
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by norm_num)
    hc.measurable.aestronglyMeasurable]
  norm_num only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← Real.sqrt_eq_rpow]
  exact (Real.sqrt_le_sqrt hprob).trans_eq (Real.sqrt_sq hD)

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
