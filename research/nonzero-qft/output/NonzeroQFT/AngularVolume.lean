module

public import NonzeroQFT.EuclideanPullback
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Orthogonal changes of variables on the joint configuration space. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit

open ConstructiveQFT.OsterwalderSchraderAxiom MeasureTheory

/-- Apply an orthogonal map to each point of a joint configuration. -/
def rotationConfigEquiv {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Q.transpose * Q = 1) :
    Config 2 n ≃L[ℝ] Config 2 n :=
  ContinuousLinearEquiv.piCongrRight fun _ : Fin n => rotationPointEquiv Q hQ

@[simp] theorem rotationConfigEquiv_apply {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Config 2 n) :
    rotationConfigEquiv Q hQ x = fun i => Q.mulVec (x i) := rfl

@[simp] theorem rotationConfigEquiv_symm_apply {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Config 2 n) :
    (rotationConfigEquiv Q hQ).symm x = fun i => Q.transpose.mulVec (x i) := rfl

private theorem measurePreserving_rotationPointEquiv (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) : MeasurePreserving (rotationPointEquiv Q hQ) := by
  have hdet_sq : Q.det * Q.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using congrArg Matrix.det hQ
  have hdet : |Q.det| = |(1 : ℝ)| := abs_eq_iff_mul_self_eq.mpr (by rwa [mul_one])
  rw [abs_one] at hdet
  have hdet_ne : Q.det ≠ 0 := by
    intro hz
    simp [hz] at hdet
  refine ⟨(rotationPointEquiv Q hQ).continuous.measurable, ?_⟩
  change Measure.map Q.mulVec volume = volume
  rw [← Matrix.coe_mulVecLin, ← Matrix.toLin'_apply',
    Real.map_matrix_volume_pi_eq_smul_volume_pi hdet_ne, abs_inv, hdet, inv_one,
    ENNReal.ofReal_one, one_smul]

/-- Simultaneous orthogonal rotation preserves product Lebesgue measure. -/
theorem measurePreserving_rotationConfigEquiv {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) :
    MeasurePreserving (rotationConfigEquiv (n := n) Q hQ) :=
  volume_preserving_pi fun _ : Fin n => measurePreserving_rotationPointEquiv Q hQ

/-- A rotation preserves the coincidence relations between insertion points. -/
@[simp] theorem rotationConfigEquiv_mem_coincidenceLocus {n : ℕ} (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hQ : Q.transpose * Q = 1) (x : Config 2 n) :
    rotationConfigEquiv Q hQ x ∈ coincidenceLocus 2 n ↔ x ∈ coincidenceLocus 2 n := by
  constructor
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨i, j, hij, (rotationPointEquiv Q hQ).injective heq⟩
  · rintro ⟨i, j, hij, heq⟩
    exact ⟨i, j, hij, congrArg (rotationPointEquiv Q hQ) heq⟩

/-- Almost every joint configuration has pairwise distinct insertion points. -/
theorem ae_injective_config (n : ℕ) : ∀ᵐ x : Config 2 n ∂volume, Function.Injective x := by
  have hdistinct : ∀ᵐ x : Config 2 n ∂volume, ∀ i j : Fin n, i ≠ j → x i ≠ x j := by
    simp only [ae_all_iff]
    intro i j hij
    let P := LinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Point 2)
    let D := P i - P j
    have hD : LinearMap.ker D ≠ ⊤ := by
      intro htop
      have hzero := LinearMap.ker_eq_top.mp htop
      have hval := congrFun (DFunLike.congr_fun hzero (Pi.single i (1 : Point 2))) (0 : Fin 3)
      simp [D, P, Ne.symm hij] at hval
    have hs : {x : Config 2 n | ¬ x i ≠ x j} = (LinearMap.ker D : Set (Config 2 n)) := by
      ext x
      simp [D, P, sub_eq_zero]
    rw [ae_iff, hs]
    exact Measure.addHaar_submodule volume _ hD
  filter_upwards [hdistinct] with x hx i j hxy
  by_contra hij
  exact hx i j hij hxy

end ConstructiveQFT.Model.Ising3D.ScalingLimit
end
