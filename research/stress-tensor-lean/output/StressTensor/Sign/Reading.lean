module

public import StressTensor.Measurement.Pair.Basic
public import StressTensor.Route.Character
public import StressTensor.Route.Axial
public import StressTensor.Route.Face
import Mathlib.Tactic.Ring

/-! A signed determination of both one-ring coefficients. The stress is
one macroscopic unit above the plane of the four spins. The folded cone
controls each raw difference even if a calibration vanishes. -/

@[expose] public section
noncomputable section
namespace StressTensor.Sign

open Filter Matrix MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Measurement (shear shear_contract shear_lattice)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {n : ℕ}

def cross : Tensor := Matrix.single 0 1 1

def sites (u v : ℤ) (n : ℕ) : Fin 2 → Site :=
  ![Route.xy (u*n) (v*n), Route.xy (-(u*n)) (-(v*n))]

def reading (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (A : Tensor) (u v : ℤ) (n : ℕ) : ℝ :=
  latticeMoment ν z ℓ (n:ℝ)⁻¹ ![Route.axis n] (sites u v n) ![A]

private theorem finite (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (ℓ : ℝ × ℝ) (A : Tensor) (u v s t : ℤ) (n : ℕ) (b : ℝ)
    (F G : SpinConfiguration → ℝ)
    (hF : ∀ σ, contract A (latticeTensor ℓ σ (Route.axis n)) = -(F σ) / b)
    (hG : ∀ σ, spinValue σ (sites u v n 0) * spinValue σ (sites u v n 1) -
      spinValue σ (sites s t n 0) * spinValue σ (sites s t n 1) = G σ) :
    reading ν z ℓ A u v n - reading ν z ℓ A s t n =
      -((n:ℝ)^3 * (z (n:ℝ)⁻¹ : ℝ)^2 * ∫ σ, F σ * G σ ∂ν.val.toMeasure) / b := by
  simp only [reading, latticeMoment, Fin.prod_univ_one, Fin.prod_univ_two, Matrix.cons_val_zero]
  rw [← integral_sub, ← integral_const_mul, ← integral_neg, ← integral_div]
  · apply integral_congr_ae
    refine Eventually.of_forall fun σ => ?_
    simp only [hF, ← hG, inv_pow, div_inv_eq_mul]
    ring
  all_goals
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

theorem finite_bond (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (hn : 0 < n) :
    reading ν z ℓ shear 1 0 n - reading ν z ℓ shear 0 1 n =
      -((n:ℝ)^3 * (z (n:ℝ)⁻¹ : ℝ)^2 * Route.axialPair ν n 0 0 n) / ℓ.1 := by
  refine finite ν z ℓ shear 1 0 0 1 n ℓ.1 (Route.J 0 (Route.axis n))
    (Route.J n (Route.axis 0)) (fun σ => shear_lattice ℓ σ _) ?_
  intro σ
  have ha : Route.axis 0 = 0 := by simp [Route.axis]
  rw [ha,Route.J_xy hn.ne']
  simp [sites]

theorem finite_face (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (hn : 0 < n) :
    reading ν z ℓ cross 1 1 n - reading ν z ℓ cross 1 (-1) n =
      -((n:ℝ)^3 * (z (n:ℝ)⁻¹ : ℝ)^2 * Route.facePair ν n 0 0 n) / ℓ.2 := by
  refine finite ν z ℓ cross 1 1 1 (-1) n ℓ.2 (Route.Jface 0 (Route.axis n))
    (Route.Jface n (Route.axis 0)) ?_ ?_
  · intro σ
    rw [cross,contract_single,one_mul]
    simp [latticeTensor, Route.Jface]
  intro σ
  have ha : Route.axis 0 = 0 := by simp [Route.axis]
  rw [ha,Route.Jface_xy hn.ne']
  simp [sites]

theorem pos_bond (hn : 0 < n)
    (h : reading ν z ℓ shear 1 0 n < reading ν z ℓ shear 0 1 n) : 0 < ℓ.1 := by
  have hb := Route.axial_nonneg ν (N := n) (M := 0) (by omega) 0 n
  have hh := sub_neg.mpr h
  rw [finite_bond ν z ℓ hn] at hh
  exact lt_of_not_ge fun he => hh.not_ge
    (div_nonneg_of_nonpos (neg_nonpos.mpr (mul_nonneg (by positivity) hb)) he)

theorem pos_face (hn : 0 < n)
    (h : reading ν z ℓ cross 1 1 n < reading ν z ℓ cross 1 (-1) n) : 0 < ℓ.2 := by
  have hb := Route.face_nonneg ν (N := n) (M := 0) (by omega) 0 n
  have hh := sub_neg.mpr h
  rw [finite_face ν z ℓ hn] at hh
  exact lt_of_not_ge fun he => hh.not_ge
    (div_nonneg_of_nonpos (neg_nonpos.mpr (mul_nonneg (by positivity) hb)) he)

end StressTensor.Sign
end
