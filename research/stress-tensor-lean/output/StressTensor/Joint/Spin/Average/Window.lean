module

public import StressTensor.Joint.Data
public import StressTensor.Spin.Product.Shell
public import NonzeroQFT.HankelBump
import NonzeroQFT.JointMeasureRiemann
import NonzeroQFT.SelectionSupport
import NonzeroQFT.Magnetization

/-! Recovering a point from a nonnegative compact average. Keep the
discrete mass error separate from the change in the position of a spin. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint.Average

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Mixing UniqueCFT.Report.Response
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt tendsto_joint_latticeRiemannSum rawMagnetization_apply_eq_tsum
    exists_box_of_hasCompactSupport)
open scoped Topology

def mass (a : ℝ) (f : RealTest) : ℝ := ∑' y : Site, a ^ 3 * f (latticePoint a y)

/-- One magnetic window, with exactly the same mesh convention as the
continuum test. Its lattice mass need not be identically one. -/
theorem mass_limit {a : ℕ → ℝ} (ha : IsVanishingMesh a) {f : RealTest}
    {x : Point 2} {s : ℝ} (hf : IsUnitBumpAt f x s) :
    Tendsto (fun j => mass (a j) f) atTop (𝓝 1) := by
  let F : Config 2 1 → ℝ := fun w => f (w 0)
  have hF : Continuous F := f.continuous.comp (continuous_apply 0)
  have hc : HasCompactSupport F := hf.hasCompactSupport.comp_homeomorph
    (Homeomorph.funUnique (Fin 1) (Point 2))
  have he : (∫ w, F w) = 1 :=
    ((volume_preserving_funUnique (Fin 1) (Point 2)).integral_comp' f).trans hf.mass
  have ht := tendsto_joint_latticeRiemannSum ha hF hc
  rw [he] at ht
  refine ht.congr fun j => ?_
  exact (Equiv.funUnique (Fin 1) Site).tsum_eq
    (fun y : Site => (a j) ^ 3 * f (latticePoint (a j) y))

private theorem average_bound (S : Finset Site) (w P : Site → ℝ)
    (hpos : ∀ y, 0 ≤ w y) {x : Site} {A B : ℝ} (hp : |P x| ≤ A)
    (hd : ∀ y, w y ≠ 0 → |P x - P y| ≤ B) :
    |P x - ∑ y ∈ S, w y * P y| ≤
      |1 - ∑ y ∈ S, w y| * A + (∑ y ∈ S, w y) * B := by
  have he : P x - ∑ y ∈ S, w y * P y =
      (1 - ∑ y ∈ S, w y) * P x + ∑ y ∈ S, w y * (P x - P y) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hp (abs_nonneg _)
  · rw [Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul, abs_of_nonneg (hpos y)]
    by_cases hy : w y = 0
    · simp [hy]
    exact mul_le_mul_of_nonneg_left (hd y hy) (hpos y)

variable {ν : CriticalState} {a : ℝ} {f : RealTest} {x : Site}
    {S : Finset Site} {H : SpinConfiguration → ℝ}

/-- A point-versus-window estimate in the original lattice law, uniform
over the external observables satisfying the stated two pairing bounds. -/
theorem compare (z : ℝ → NormalizationFactor) (ha : 0 < a)
    (hc : HasCompactSupport (f : Point 2 → ℝ)) (hf : ∀ w, 0 ≤ f w)
    (hH : SpinLocal S H) {A B : ℝ}
    (hp : |∫ σ, spinValue σ x * H σ ∂ν.val.toMeasure| ≤ A)
    (hd : ∀ y, f (latticePoint a y) ≠ 0 →
      |∫ σ, (spinValue σ x - spinValue σ y) * H σ ∂ν.val.toMeasure| ≤ B) :
    |∫ σ, (magnetic z a x σ - (z a : ℝ) * rawMagnetization a σ f) * H σ ∂ν.val.toMeasure| ≤
      (z a : ℝ) * (|1 - mass a f| * A + mass a f * B) := by
  obtain ⟨R, hR₀⟩ := exists_box_of_hasCompactSupport ha hc
  have hR : ∀ y ∉ box R, f (latticePoint a y) = 0 := hR₀
  let w : Site → ℝ := fun y => a ^ 3 * f (latticePoint a y)
  let P (y : Site) := ∫ σ, spinValue σ y * H σ ∂ν.val.toMeasure
  have hi (y : Site) : Integrable (fun σ => spinValue σ y * H σ) ν.val.toMeasure :=
    ((spin_local y).product hH).integrable ν.val
  have he (σ : SpinConfiguration) :
      (magnetic z a x σ - (z a : ℝ) * rawMagnetization a σ f) * H σ =
        (z a : ℝ) * (spinValue σ x * H σ - ∑ y ∈ box R, w y * (spinValue σ y * H σ)) := by
    have hraw : rawMagnetization a σ f =
        ∑' y, a ^ 3 * spinValue σ y * f (latticePoint a y) :=
      rawMagnetization_apply_eq_tsum ha σ f
    rw [magnetic, hraw, tsum_eq_sum (s := box R)
      (fun y hy => by rw [hR y hy, mul_zero]), ← mul_sub, mul_assoc, sub_mul, Finset.sum_mul]
    congr 2
    exact Finset.sum_congr rfl fun y _ => by unfold w; ring
  have hm : mass a f = ∑ y ∈ box R, w y :=
    tsum_eq_sum (fun y hy => by rw [hR y hy, mul_zero])
  have hdiff (y : Site) (h : w y ≠ 0) : |P x - P y| ≤ B := by
    have h' := hd y (fun he => h (by simp [w, he]))
    simp only [sub_mul, integral_sub (hi x) (hi y)] at h'
    exact h'
  simp only [he]
  rw [integral_const_mul, integral_sub (hi x)
    (integrable_finsetSum _ (fun y _ => (hi y).const_mul (w y))),
    integral_finsetSum _ (fun y _ => (hi y).const_mul (w y)), abs_mul, abs_of_pos (z a).property, hm]
  simp only [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (average_bound (box R) w P
    (fun y => mul_nonneg (pow_nonneg ha.le _) (hf _)) hp hdiff) (z a).property.le

end StressTensor.Joint.Average
end
