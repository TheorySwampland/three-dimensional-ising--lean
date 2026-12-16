module

public import UniqueCFT.Lattice.Report.Vector.Trial
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Linarith

/-! Each coordinate derivative is the derivative of its scalar
reading, including the automatic zero layers outside the trial box. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.Step

open QFTModel.Ising3D
open scoped Classical ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A} (D : Step P n w a)
    {j k : ℕ} {B : ℝ}

theorem scalarLayer_derivative (j k : ℕ) (y : Table P.menu.A k)
    (u h : Space P.menu.A) :
    fderiv ℝ (D.scalarLayer j k y) u h = w.value^k *
      layer a (fun x => fderiv ℝ (D.trial (8*j) x) u h) k y := by
  cases k with
  | zero =>
    have he := ((D.trial_analytic (8*j) (pin a 0 y) u).differentiableAt.hasFDerivAt.const_mul
      (w.value^0)).fderiv
    exact DFunLike.congr_fun he h
  | succ k =>
    let x := pin a (k+1) y
    have he := (((D.trial_analytic (8*j) x u).differentiableAt.hasFDerivAt.sub
      (D.trial_analytic (8*j) (cut a k x) u).differentiableAt.hasFDerivAt).const_mul
        (w.value^(k+1))).fderiv
    exact DFunLike.congr_fun he h

theorem vectorDerivative_apply (j : ℕ) (u h : Space P.menu.A)
    (k : ℕ) (y : Table P.menu.A k) :
    D.vectorDerivative j u h k y = w.value^k *
      layer a (fun x => fderiv ℝ (D.trial (8*j) x) u h) k y := by
  let e : Space P.menu.A →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj y).comp (lp.evalCLM ℝ (fun i => Table P.menu.A i → ℝ) ∞ k)
  have ht : e ∘ D.vectorTrial j = D.scalarLayer j k y :=
    funext fun _ => D.vectorTrial_apply _ _ _ _
  have hd := e.hasFDerivAt.comp u (D.vectorTrial_analytic j u).differentiableAt.hasFDerivAt
  rw [ht] at hd
  exact (DFunLike.congr_fun hd.fderiv h).symm.trans (D.scalarLayer_derivative _ _ _ _ _)

theorem vectorTrial_off (h : 8*j < k) (u : Space P.menu.A) (y : Table P.menu.A k) :
    D.vectorTrial j u k y = 0 := by rw [vectorTrial_apply,D.scalarLayer_zero h]; rfl

theorem vectorDerivative_off (h : 8*j < k) (u v : Space P.menu.A) (y : Table P.menu.A k) :
    D.vectorDerivative j u v k y = 0 := by
  rw [vectorDerivative_apply, ← scalarLayer_derivative, D.scalarLayer_zero h]
  simp

theorem norm_le_points (hB : 0 ≤ B) {u : Space P.menu.A}
    (h : ∀ k (y : Table P.menu.A k), |u k y| ≤ B) : ‖u‖ ≤ B := by
  apply lp.norm_le_of_forall_le hB
  exact fun k => (pi_norm_le_iff_of_nonneg hB).mpr fun y => by rw [Real.norm_eq_abs]; exact h k y

end UniqueCFT.Report.Radial.Step
end
