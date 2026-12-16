module

public import UniqueCFT.Conformal.Modular.Bisognano.Kernel
public import UniqueCFT.Analysis.Modular.Bisognano.Phase
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-! The complex boost phase in flattened coordinates.
The three coefficients needed to recover any momentum coordinate
are local to its particle block and entire in the rapidity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular.Bisognano

open Complex
open scoped ContDiff

variable {n : ℕ}

namespace BoostBlock

def coord (i : Fin n) (j : Fin 3) : Fin (n * (2 + 1)) := finProdFinEquiv (i, j)

def angle (z : ℂ) (p x : Fin (n * (2 + 1)) → ℝ) : ℂ :=
  I * ∑ i : Fin n,
    ((p (coord i 0) : ℂ) * (cosh z * x (coord i 0) + sinh z * x (coord i 1)) +
     (p (coord i 1) : ℂ) * (sinh z * x (coord i 0) + cosh z * x (coord i 1)) +
     (p (coord i 2) : ℂ) * x (coord i 2))

private theorem angle_basis (z : ℂ) (p : Fin (n * (2 + 1)) → ℝ) (i : Fin n) (j : Fin 3) :
    angle z p (Pi.single (coord i j) 1) =
      I * ![(p (coord i 0) : ℂ) * cosh z + p (coord i 1) * sinh z,
        (p (coord i 0) : ℂ) * sinh z + p (coord i 1) * cosh z,
        (p (coord i 2) : ℂ)] j := by
  unfold angle
  rw [Finset.sum_eq_single i]
  · fin_cases j <;> simp [coord]
  · intro k _ hk
    simp [coord, hk]
  · simp

private def inverseBlock (j : Fin 3) (z : ℂ) : Fin 3 → ℂ :=
  ![![-I * cosh z, I * sinh z, 0],
    ![I * sinh z, -I * cosh z, 0],
    ![0, 0, -I]] j

private theorem inverseBlock_entire (j k : Fin 3) :
    Differentiable ℂ (fun z => inverseBlock j z k) := by
  fin_cases j <;> fin_cases k <;> simp [inverseBlock]

private theorem inverseBlock_apply (z : ℂ) (p : Fin (n * (2 + 1)) → ℝ) (i : Fin n) (j : Fin 3) :
    (p (coord i j) : ℂ) =
      inverseBlock j z 0 * angle z p (Pi.single (coord i 0) 1) +
      inverseBlock j z 1 * angle z p (Pi.single (coord i 1) 1) +
      inverseBlock j z 2 * angle z p (Pi.single (coord i 2) 1) := by
  rw [angle_basis, angle_basis, angle_basis]
  fin_cases j
  · calc
      _ = -(I ^ 2) * (p (coord i 0) : ℂ) * (cosh z ^ 2 - sinh z ^ 2) := by
        rw [I_sq, cosh_sq_sub_sinh_sq]; simp
      _ = _ := by
        conv_rhs => simp [inverseBlock]
        ring
  · calc
      _ = -(I ^ 2) * (p (coord i 1) : ℂ) * (cosh z ^ 2 - sinh z ^ 2) := by
        rw [I_sq, cosh_sq_sub_sinh_sq]; simp
      _ = _ := by
        conv_rhs => simp [inverseBlock]
        ring
  · calc
      _ = -(I ^ 2) * (p (coord i 2) : ℂ) := by rw [I_sq]; simp
      _ = _ := by
        conv_rhs => simp [inverseBlock]
        ring

theorem angle_inverse (k : Fin (n * (2 + 1))) :
    ∃ B : Fin (n * (2 + 1)) → ℂ → ℂ, (∀ l, Differentiable ℂ (B l)) ∧
      ∀ z (p : Fin (n * (2 + 1)) → ℝ), (p k : ℂ) = ∑ l, B l z * angle z p (Pi.single l 1) := by
  obtain ⟨⟨i, j⟩, rfl⟩ := (finProdFinEquiv (m := n) (n := 2 + 1)).surjective k
  refine ⟨fun l z =>
    (if l = coord i 0 then inverseBlock j z 0 else 0) +
    (if l = coord i 1 then inverseBlock j z 1 else 0) +
    (if l = coord i 2 then inverseBlock j z 2 else 0), ?_, ?_⟩
  · intro l
    apply Differentiable.add
    · apply Differentiable.add
      · by_cases h : l = coord i 0
        · simp only [ite_eq_left h]; exact inverseBlock_entire j 0
        · simp only [ite_eq_right h]; exact differentiable_const _
      · by_cases h : l = coord i 1
        · simp only [ite_eq_left h]; exact inverseBlock_entire j 1
        · simp only [ite_eq_right h]; exact differentiable_const _
    · by_cases h : l = coord i 2
      · simp only [ite_eq_left h]; exact inverseBlock_entire j 2
      · simp only [ite_eq_right h]; exact differentiable_const _
  · intro z p
    simp only [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    exact inverseBlock_apply z p i j

theorem linear_form {m : ℕ} (F : (Fin m → ℝ) → ℂ)
    (ha : ∀ x y, F (x + y) = F x + F y) (hs : ∀ r : ℝ, ∀ x, F (r • x) = (r : ℂ) * F x) :
    ∃ L : (Fin m → ℝ) →L[ℝ] ℂ, ∀ x, F x = L x := by
  let L : (Fin m → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := F, map_add' := ha, map_smul' := fun r x => by
        rw [RingHom.id_apply, ← Complex.coe_smul, smul_eq_mul, hs] }
  exact ⟨L.toContinuousLinearMap, fun _ => rfl⟩

end BoostBlock

open BoostBlock

def boostPhase (n : ℕ) : Phase (n * (2 + 1)) where
  angle := angle
  smooth := by
    have hor : ContDiff ℝ ∞ Complex.ofReal := Complex.ofRealCLM.contDiff
    have hc : ContDiff ℝ ∞ cosh := Complex.contDiff_cosh.restrict_scalars ℝ
    have hs : ContDiff ℝ ∞ sinh := Complex.contDiff_sinh.restrict_scalars ℝ
    unfold angle
    fun_prop
  entire := by
    intro p x
    unfold angle
    fun_prop
  position := by
    intro z p
    apply linear_form
    · intro x y
      unfold angle
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply congrArg (I * ·)
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, ofReal_add]; ring
    · intro r x
      unfold angle
      rw [mul_left_comm (r : ℂ) I, Finset.mul_sum _ _ (r : ℂ)]
      apply congrArg (I * ·)
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]; ring
  momentum := by
    intro z x
    apply linear_form
    · intro p q
      unfold angle
      rw [← mul_add, ← Finset.sum_add_distrib]
      apply congrArg (I * ·)
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, ofReal_add]; ring
    · intro r p
      unfold angle
      rw [mul_left_comm (r : ℂ) I, Finset.mul_sum _ _ (r : ℂ)]
      apply congrArg (I * ·)
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.smul_apply, smul_eq_mul, ofReal_mul]; ring
  inverse := angle_inverse

theorem boostPhase_angle (z : ℂ) (p x : Fin (n * (2 + 1)) → ℝ) :
    (boostPhase n).angle z p x = exponent z (GNS.flatPoint p) (GNS.flatPoint x) := by
  change angle z p x = _
  simp [angle, exponent, GNS.flatPoint, rotated, Fin.sum_univ_succ, coord, add_assoc]

end UniqueCFT.Modular.Bisognano
end
