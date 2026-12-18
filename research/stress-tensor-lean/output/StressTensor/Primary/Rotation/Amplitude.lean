module

public import StressTensor.Affine.Norm.Energy
public import StressTensor.Affine.Norm.Change
import Mathlib.Tactic.Positivity

/-! A constant gain differentiates the order-n moment by multiplication
by n. A single amplified second moment therefore bounds the full
differentiated energy by a positive series comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.Primary.Rotation

open Filter MeasureTheory ProbabilityTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Local StressTensor.Affine UniqueCFT.Observation UniqueCFT.Observation.Mixture
open StressTensor.Affine.Norm (tangentMoment tensor coefficient energy tangentDensity)
open scoped Topology RealInnerProductSpace

variable {Ω I : Type*} [Fintype Ω] [Fintype I]
    (p : Ω → ℝ) (S : Ω → EuclideanSpace ℝ I)

omit [Fintype I] in
theorem tangent_gain (n : ℕ) (t : Fin n → I) :
    tangentMoment p S S n t = n * tensor p S n t := by
  rw [tangentMoment,tensor,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have he (j : Fin n) : S i (t j) * ∏ k ∈ Finset.univ.erase j, S i (t k) =
      ∏ k, S i (t k) := Finset.mul_prod_erase _ (fun k => S i (t k)) (Finset.mem_univ j)
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_left_comm _ _ _

theorem coefficient_gain (n : ℕ) :
    coefficient n (tangentMoment p S S n) ≤
      contraction p p (fun i => (4:ℝ) • S i) (fun i => (4:ℝ) • S i) n / n.factorial := by
  rw [← sum_moment_mul _ _ _ _ (EuclideanSpace.basisFun I ℝ),coefficient]
  simp only [tangent_gain, Norm.tensor_amplified, ← sq,mul_pow,← Finset.mul_sum,← mul_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_right _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hn : (n:ℝ) ≤ 2^n := by exact_mod_cast n.lt_two_pow_self.le
  calc
    _ ≤ (3:ℝ)^n * (2^n)^2 := by gcongr
    _ = ((3:ℝ)*2^2)^n := by rw [mul_pow,← pow_mul,← pow_mul,Nat.mul_comm n 2]
    _ ≤ ((4:ℝ)^2)^n := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = ((4:ℝ)^n)^2 := by rw [← pow_mul,← pow_mul,Nat.mul_comm n 2]

variable {K B C : ℝ} (hp : ∀ i, 0 ≤ p i) (h1 : ∑ i, p i = 1)

include hp h1

theorem energy_gain (hb : RpowBound (stdGaussian (EuclideanSpace ℝ I))
    (density p (fun i => (4:ℝ) • S i)) 2 C) :
    energy p S S ≤ C := by
  have h := hb.integral_le
  simp only [Real.rpow_two,integral_density_sq] at h
  refine le_trans ?_ h
  refine le_of_tendsto_of_tendsto' (Norm.energy_tendsto p S S hp h1)
    (hasSum_contraction p p (fun i => (4:ℝ) • S i)
      (fun i => (4:ℝ) • S i)).tendsto_sum_nat ?_
  exact fun _ => Finset.sum_le_sum (fun n _ => coefficient_gain p S n)

theorem gain_weight (hb : RpowBound (stdGaussian (EuclideanSpace ℝ I))
    (density p (fun i => (4:ℝ) • S i)) 2 C)
    (hd : RpowBound (stdGaussian (EuclideanSpace ℝ I)) (density p S) (-8) B)
    (U : Ω → EuclideanSpace ℝ I)
    (hu : RpowBound (stdGaussian (EuclideanSpace ℝ I)) (density p U) 4 K) :
    L2Bound (reportLaw p U) (Local.score p S S) (Real.sqrt (K+B+2*C^2)) := by
  refine Norm.score_change (isDensity p U hp h1) (continuous_density p U).measurable
    (density_pos p U hp h1) (density_pos p S hp h1)
    (continuous_score p S S hp h1).measurable hu hd ?_
  have he (x) : density p S x * Local.score p S S x = tangentDensity p S S x :=
    weighted_score _ _ _ _ (density_pos p S hp h1 x).ne'
  simp only [he]
  have hn : 0 ≤ energy p S S := tsum_nonneg fun n => Norm.coefficient_nonneg _ _
  exact (Norm.tangent_fourth p S S hp h1).relax
    (pow_le_pow_left₀ hn (energy_gain p S hp h1 hb) 2)

end StressTensor.Primary.Rotation
end
