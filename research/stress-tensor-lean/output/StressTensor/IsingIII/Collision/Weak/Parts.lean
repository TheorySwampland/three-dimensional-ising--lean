module

public import StressTensor.IsingIII.Collision.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Transpose real directional derivatives in a four-point configuration.
The kernel only needs to be smooth on the support of the test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Collision.Weak

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology ContDiff

local notation "E" => Config 2 4
variable {m : ℕ} {f φ : E → ℝ}

private def along (d : E) (g : E → ℝ) : E → ℝ := fun x => fderiv ℝ g x d

private theorem along_smooth (d : E) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (along d φ) :=
  (hφ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem along_comm (u v : E) (hφ : ContDiff ℝ ∞ φ) :
    along u (along v φ) = along v (along u φ) := by
  funext x
  have hd : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := ∞) (by simp)).differentiable (by simp) x
  change fderiv ℝ (fun y => fderiv ℝ φ y v) x u = fderiv ℝ (fun y => fderiv ℝ φ y u) x v
  simp only [fderiv_clm_apply hd (differentiableAt_const _),
    fderiv_const_apply, ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply]
  exact hφ.contDiffAt.isSymmSndFDerivAt (by simp) u v

private theorem smooth_deriv_at {x : E} (hf : ContDiffAt ℝ ∞ f x) (m : ℕ) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
  (hf.of_le (show (↑(m + 1) : ℕ∞ω) ≤ ∞ by simp)).differentiableAt_iteratedFDeriv
    (Nat.cast_lt.mpr m.lt_succ_self)

private theorem eval_succ (v : Fin (m + 1) → E) (hφ : ContDiff ℝ ∞ φ) :
    (fun x => iteratedFDeriv ℝ (m + 1) φ x v) =
      along (v 0) (fun x => iteratedFDeriv ℝ m φ x (Fin.tail v)) := by
  funext x
  exact (smooth_deriv_at hφ.contDiffAt m).iteratedFDeriv_succ_apply_left'

theorem smooth_test (v : Fin m → E) (hφ : ContDiff ℝ ∞ φ) :
    ContDiff ℝ ∞ (fun x => iteratedFDeriv ℝ m φ x v) := by
  induction m with
  | zero => simpa only [iteratedFDeriv_zero_apply] using hφ
  | succ m ih =>
    rw [eval_succ v hφ]
    exact along_smooth _ (ih _)

theorem support_test (v : Fin m → E) :
    tsupport (fun x => iteratedFDeriv ℝ m φ x v) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  refine support_iteratedFDeriv_subset (𝕜 := ℝ) m (f := φ) ?_
  intro he
  apply hx
  simp [he]

/-- Commute one direction through an arbitrary derivative of the test.
Only the symmetry of the second derivative is needed. -/
private theorem along_test (d : E) (v : Fin m → E) (hφ : ContDiff ℝ ∞ φ) :
    (fun x => iteratedFDeriv ℝ m (along d φ) x v) =
      along d (fun x => iteratedFDeriv ℝ m φ x v) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [eval_succ v (along_smooth d hφ), eval_succ v hφ, ih]
    exact along_comm _ _ (smooth_test _ hφ)

theorem integrable (v : Fin m → E) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) :
    Integrable (fun x => iteratedFDeriv ℝ m f x v * φ x) volume := by
  refine (continuous_of_tsupport ?_).integrable_of_hasCompactSupport hc.mul_left
  intro x hx
  exact ((smooth_deriv_at (hf x (tsupport_mul_subset_right hx)) m).continuousMultilinear_apply_const
    v).continuousAt.mul hφ.continuous.continuousAt

private theorem along_support (d : E) : tsupport (along d φ) ⊆ tsupport φ := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  exact hx (by simp only [along, fderiv_of_notMem_tsupport ℝ hn, zero_apply])

/-- Transfer all directions to the test without reversing their order. -/
theorem parts (v : Fin m → E) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hf : ∀ x ∈ tsupport φ, ContDiffAt ℝ ∞ f x) :
    Integrable (fun x => iteratedFDeriv ℝ m f x v * φ x) volume ∧
    Integrable (fun x => f x * iteratedFDeriv ℝ m φ x v) volume ∧
    (∫ x, iteratedFDeriv ℝ m f x v * φ x) =
      (-1 : ℝ) ^ m * ∫ x, f x * iteratedFDeriv ℝ m φ x v := by
  let : Measure.IsAddHaarMeasure (volume : Measure E) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin 4 => (volume : Measure (Point 2)))
  induction m generalizing φ with
  | zero =>
    have hi := integrable v hφ hc hf
    exact ⟨hi, hi, by rw [pow_zero, one_mul]; rfl⟩
  | succ m ih =>
    let F (x : E) := iteratedFDeriv ℝ m f x (Fin.tail v)
    have hF (x) (hx : x ∈ tsupport φ) : DifferentiableAt ℝ F x :=
      (smooth_deriv_at (hf x hx) m).continuousMultilinear_apply_const _
    have hfd (x) (hx : x ∈ tsupport (along (v 0) φ)) := hf x (along_support _ hx)
    obtain ⟨hi, hj, he⟩ := ih (Fin.tail v) (along_smooth (v 0) hφ)
      (hc.fderiv_apply ℝ (v 0)) hfd
    have ht : (fun x => iteratedFDeriv ℝ m (along (v 0) φ) x (Fin.tail v)) =
        fun x => iteratedFDeriv ℝ (m + 1) φ x v :=
      (along_test _ _ hφ).trans (eval_succ v hφ).symm
    have hEq : (fun x => iteratedFDeriv ℝ (m + 1) f x v * φ x) =
        fun x => fderiv ℝ F x (v 0) * φ x := by
      funext x
      by_cases hx : x ∈ tsupport φ
      · exact congrArg (· * φ x) (smooth_deriv_at (hf x hx) m).iteratedFDeriv_succ_apply_left'
      · simp only [image_eq_zero_of_notMem_tsupport hx, mul_zero]
    have hk := integrable v hφ hc hf
    rw [hEq] at hk
    have hparts := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hk hi
      (integrable (Fin.tail v) hφ hc hf) hF (fun x _ => hφ.differentiable (by simp) x)
    simp_rw [show ∀ x, iteratedFDeriv ℝ m (along (v 0) φ) x (Fin.tail v) =
      iteratedFDeriv ℝ (m + 1) φ x v from fun x => congrFun ht x] at hj he
    refine ⟨integrable v hφ hc hf, hj, ?_⟩
    change (∫ x, F x * fderiv ℝ φ x (v 0)) = _ at he
    rw [hEq, neg_eq_iff_eq_neg.mp hparts.symm, he, pow_succ', mul_assoc, neg_one_mul]

end StressTensor.IsingIII.Collision.Weak
end
