module

public import StressTensor.IsingIII.EvenCurrent.Null.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases

/-! Cartesian polarization of a real family of sphere states.
A half turn takes one standard complex null direction to its conjugate,
so the proportionality constant can be chosen real. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open UniqueCFT.Radial
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open StressTensor.IsingIII.RadialSpin.Odd
open scoped ComplexConjugate

variable {m : ℕ} {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Q D : Rank.Index m → Space μ}

def polar (Q : Rank.Index m → Space μ) (z : Fin 3 → ℂ) (F : Space μ →L[ℝ] ℝ) : ℂ :=
  ∑ v, (∏ i, z (v i)) * (F (Q v) : ℂ)

theorem polar_scale (Q : Rank.Index m → Space μ) (c : ℂ) (z : Fin 3 → ℂ)
    (F : Space μ →L[ℝ] ℝ) : polar Q (c • z) F = c^m * polar Q z F := by
  simp only [polar, Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Fin.prod_const,
    Finset.mul_sum, mul_assoc]

theorem polar_conj (Q : Rank.Index m → Space μ) (z : Fin 3 → ℂ) (F : Space μ →L[ℝ] ℝ) :
    conj (polar Q z F) = polar Q (fun i => conj (z i)) F := by
  simp only [polar, map_sum, map_mul, map_prod, Complex.conj_ofReal]

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Rotating every index is equivalent to rotating the exterior reading. -/
theorem polar_turn (hQ : Rank.Covariant hμ Q) {i j : Fin 3} (hij : i < j)
    (t : ℝ) (z : Fin 3 → ℂ) (F : Space μ →L[ℝ] ℝ) :
    polar Q (turnVec i j t z) F =
      polar Q z (F.comp (turn hμ i j t).toContinuousLinearMap) := by
  simp only [polar, ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    hQ i j hij, Rank.rotate, map_sum, map_smul, smul_eq_mul, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_prod, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm (s := Finset.univ (α := Rank.Index m))
    (t := Finset.univ (α := Rank.Index m))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_mul]
  have he := Fintype.prod_sum (κ := fun _ : Fin m => Fin 3)
    (fun k b => z b * (planeTurn i j t (axis b) (w k) : ℂ))
  simp only [Finset.prod_mul_distrib] at he
  exact congrArg (· * (F (Q w) : ℂ)) he

private theorem conjugate_turn :
    turnVec 1 2 (Real.pi / 2) ![1, -Complex.I, 0] = ![1, Complex.I, 0] := by
  have h : (1 : Fin 3) ≠ 2 := by decide
  funext i
  fin_cases i
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, turnVec_other (by decide) (by decide)]
    rfl
  · change turnVec 1 2 _ _ 1 = _
    rw [turnVec_i h, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
    simp
  · change turnVec 1 2 _ _ 2 = _
    rw [turnVec_j h, mul_div_cancel₀ _ two_ne_zero, Real.cos_pi, Real.sin_pi]
    simp

/-- A single coefficient, common to every reading, extends from one
highest polarization to every complex null vector. -/
theorem polar_real (hQ : Rank.Covariant hμ Q) (hD : Rank.Covariant hμ D) {c : ℂ}
    (h : ∀ F, polar Q ![1, -Complex.I, 0] F = c * polar D ![1, -Complex.I, 0] F)
    (z : Fin 3 → ℂ) (hz : (∑ i, z i * z i) = 0) (F : Space μ →L[ℝ] ℝ) :
    polar Q z F = (c.re : ℂ) * polar D z F := by
  let P := fun (z : Fin 3 → ℂ) => ∀ F, polar Q z F = (c.re : ℂ) * polar D z F
  refine null_induction P ?_ ?_ ?_ z hz F
  · intro L
    have h₁ : polar Q ![1, Complex.I, 0] L = c * polar D ![1, Complex.I, 0] L := by
      rw [← conjugate_turn, polar_turn hμ hQ (by decide), polar_turn hμ hD (by decide), h]
    have h₂ := congrArg (conj : ℂ → ℂ) (h L)
    have he : (fun i => conj ((![1, -Complex.I, 0] : Fin 3 → ℂ) i)) = ![1, Complex.I, 0] := by
      funext i
      fin_cases i <;> simp
    rw [polar_conj, map_mul, polar_conj, he] at h₂
    apply mul_left_cancel₀ (two_ne_zero : (2:ℂ) ≠ 0)
    rw [two_mul, ← mul_assoc, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.add_conj,
      add_mul]
    exact congrArg₂ (· + ·) h₁ h₂
  · intro b v hv L
    rw [polar_scale, polar_scale, hv L, mul_left_comm]
  · intro i j hij t v hv L
    rw [polar_turn hμ hQ hij, polar_turn hμ hD hij]
    exact hv _

end StressTensor.IsingIII.EvenCurrent
end
