module

public import StressTensor.IsingIII.WardCharge.Observable.Local.Current.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-! Contraction of a distributional stress tensor with a conformal Killing field.
The product rule is taken on Schwartz tests. The codomain of the tensor only
needs the algebraic structure of a complex vector space. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Observable.Local.Contract

open QFTInfra.Foundation (Point)
open Current (Test)
open scoped ContDiff

/-- Diagonal entries of the inverse metric in time-first coordinates. -/
def sign (i : Fin 3) : ℂ := if i = 0 then 1 else -1

/-- Each component acts by multiplication on Schwartz tests. -/
def Temperate (X : Point 2 → Fin 3 → ℂ) : Prop :=
  ∀ j, Function.HasTemperateGrowth (fun x => X x j)

/-- The conformal Killing equation with both indices raised. -/
def Killing (X : Point 2 → Fin 3 → ℂ) : Prop :=
  ∃ w : Point 2 → ℂ, ∀ (x : Point 2) (i j : Fin 3),
    sign i * lineDeriv ℝ (fun y => X y j) x (Pi.single i 1) +
      sign j * lineDeriv ℝ (fun y => X y i) x (Pi.single j 1) =
        if i = j then 2 * sign i * w x else 0

/-- Multiplication by a single contravariant component. -/
def weight (X : Point 2 → Fin 3 → ℂ) (j : Fin 3) : Test →L[ℂ] Test :=
  SchwartzMap.smulLeftCLM ℂ (fun x => X x j)

theorem weight_apply {X : Point 2 → Fin 3 → ℂ} (hX : Temperate X)
    (j : Fin 3) (f : Test) (x : Point 2) : weight X j f x = X x j * f x :=
  SchwartzMap.smulLeftCLM_apply_apply (hX j) f x

theorem weight_compact {X : Point 2 → Fin 3 → ℂ} (hX : Temperate X)
    (j : Fin 3) {f : Test} (hf : HasCompactSupport ⇑f) :
    HasCompactSupport ⇑(weight X j f) := by
  rw [weight, SchwartzMap.smulLeftCLM_apply (hX j)]
  exact HasCompactSupport.smul_left (f := fun y => X y j) hf

/-- The test corresponding to `(∂ᵢ Xʲ) f`. This expression is Schwartz
without a separate growth hypothesis on derivatives or on the conformal factor. -/
def defect (X : Point 2 → Fin 3 → ℂ) (f : Test) (i j : Fin 3) : Test :=
  Current.partial i (weight X j f) - weight X j (Current.partial i f)

theorem defect_apply {X : Point 2 → Fin 3 → ℂ} (hX : Temperate X)
    (f : Test) (i j : Fin 3) (x : Point 2) :
    defect X f i j x = lineDeriv ℝ (fun y => X y j) x (Pi.single i 1) * f x := by
  have hx : LineDifferentiableAt ℝ (fun y => X y j) x (Pi.single i 1) :=
    ((hX j).1.differentiable (by simp) x).lineDifferentiableAt
  have hf : LineDifferentiableAt ℝ f x (Pi.single i 1) :=
    (f.differentiable x).lineDifferentiableAt
  have hmul : lineDeriv ℝ (fun y => X y j * f y) x (Pi.single i 1) =
      lineDeriv ℝ (fun y => X y j) x (Pi.single i 1) * f x +
        X x j * lineDeriv ℝ f x (Pi.single i 1) := by
    unfold LineDifferentiableAt at hx hf
    simpa only [lineDeriv, zero_smul, add_zero] using deriv_fun_mul hx hf
  change Current.partial i (weight X j f) x - weight X j (Current.partial i f) x = _
  rw [Current.partial_apply, weight_apply hX, Current.partial_apply,
    show ⇑(weight X j f) = (fun y => X y j * f y) from funext (weight_apply hX j f),
    hmul, add_sub_cancel_right]

/-- The symmetrized derivative is pure trace as a family of Schwartz tests.
The time-time component supplies a single Schwartz representative of `2 w f`. -/
theorem Killing.symmetrize {X : Point 2 → Fin 3 → ℂ} (hK : Killing X)
    (hX : Temperate X) (f : Test) :
    ∃ g : Test, ∀ i j, sign i • defect X f i j + sign j • defect X f j i =
      if i = j then sign i • g else 0 := by
  obtain ⟨w, hw⟩ := hK
  let g := defect X f 0 0 + defect X f 0 0
  have hg (x : Point 2) : g x = 2 * w x * f x := by
    change defect X f 0 0 x + defect X f 0 0 x = _
    rw [defect_apply hX, ← add_mul]
    simpa only [sign, ite_true, one_mul, mul_one] using
      congrArg (fun c : ℂ => c * f x) (hw x 0 0)
  refine ⟨g, fun i j => SchwartzMap.ext fun x => ?_⟩
  change sign i * defect X f i j x + sign j * defect X f j i x = _
  rw [defect_apply hX, defect_apply hX, ← mul_assoc, ← mul_assoc, ← add_mul, hw]
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    change 2 * sign i * w x * f x = sign i * g x
    rw [hg]
    ring
  · simp only [ite_eq_right hij, zero_mul]
    rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The contracted covariant current `Jᵢ = ∑ⱼ Tᵢⱼ Xʲ`. -/
def current (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] E) (X : Point 2 → Fin 3 → ℂ)
    (i : Fin 3) : Test →ₗ[ℂ] E :=
  ∑ j, (T i j).comp (weight X j).toLinearMap

theorem current_apply (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] E) (X : Point 2 → Fin 3 → ℂ)
    (i : Fin 3) (f : Test) : current T X i f = ∑ j, T i j (weight X j f) := by
  rw [current, LinearMap.sum_apply]
  rfl

theorem signed_sum (v : Fin 3 → E) :
    (∑ i, sign i • v i) = 0 ↔ v 0 = ∑ k : Fin 2, v k.succ := by
  rw [Fin.sum_univ_succ]
  simp only [sign, ite_true, Fin.succ_ne_zero, ite_false, one_smul, neg_one_smul,
    Finset.sum_neg_distrib, ← sub_eq_add_neg, sub_eq_zero]

/-- Pairing the derivative term against a symmetric, traceless tensor vanishes. -/
theorem defect_sum (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] E)
    (hsym : ∀ i j f, T i j f = T j i f)
    (htrace : ∀ f, T 0 0 f = ∑ k : Fin 2, T k.succ k.succ f)
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) (f : Test) :
    (∑ i, ∑ j, sign i • T i j (defect X f i j)) = 0 := by
  obtain ⟨g, hg⟩ := hK.symmetrize hX f
  let A (i j : Fin 3) := sign i • T i j (defect X f i j)
  have hA (i j : Fin 3) : A i j + A j i =
      if i = j then sign i • T i j g else 0 := by
    unfold A
    rw [hsym j i, ← map_smul, ← map_smul, ← map_add, hg]
    split
    · exact map_smul _ _ _
    · exact map_zero _
  have hsum : (∑ i, ∑ j, A i j) + (∑ i, ∑ j, A j i) = 0 := by
    simp only [← Finset.sum_add_distrib, hA, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    exact (signed_sum (fun i => T i i g)).mpr (htrace g)
  rw [show (∑ i, ∑ j, A j i) = ∑ i, ∑ j, A i j from Finset.sum_comm] at hsum
  apply (smul_eq_zero_iff_right (show (2 : ℂ) ≠ 0 from two_ne_zero)).mp
  rw [two_smul]
  exact hsum

/-- Conservation at a single test uses the column identities only on its
three componentwise multiples. -/
theorem conserved_at (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] E)
    (hsym : ∀ i j f, T i j f = T j i f)
    (htrace : ∀ f, T 0 0 f = ∑ k : Fin 2, T k.succ k.succ f)
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) (f : Test)
    (hdiv : ∀ j, T 0 j (Current.partial 0 (weight X j f)) =
      ∑ k : Fin 2, T k.succ j (Current.partial k.succ (weight X j f))) :
    current T X 0 (Current.partial 0 f) =
      ∑ k : Fin 2, current T X k.succ (Current.partial k.succ f) := by
  have hz : (∑ i, ∑ j, sign i • T i j (Current.partial i (weight X j f))) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun j _ =>
      (signed_sum (fun i => T i j (Current.partial i (weight X j f)))).mpr (hdiv j)
  have hd := defect_sum T hsym htrace X hX hK f
  simp only [defect, map_sub, smul_sub, Finset.sum_sub_distrib, hz, zero_sub, neg_eq_zero] at hd
  apply (signed_sum (fun i => current T X i (Current.partial i f))).mp
  simp only [current_apply, Finset.smul_sum]
  exact hd

/-- Distributional conservation holds on the entire Schwartz space. -/
theorem current_conserved (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] E)
    (hsym : ∀ i j f, T i j f = T j i f)
    (htrace : ∀ f, T 0 0 f = ∑ k : Fin 2, T k.succ k.succ f)
    (hdiv : ∀ j f, T 0 j (Current.partial 0 f) =
      ∑ k : Fin 2, T k.succ j (Current.partial k.succ f))
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) (f : Test) :
    current T X 0 (Current.partial 0 f) =
      ∑ k : Fin 2, current T X k.succ (Current.partial k.succ f) :=
  conserved_at T hsym htrace X hX hK f fun j => hdiv j _

theorem conserved (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] ℂ)
    (hsym : ∀ i j f, T i j f = T j i f)
    (htrace : ∀ f, T 0 0 f = ∑ k : Fin 2, T k.succ k.succ f)
    (hdiv : ∀ j f, T 0 j (Current.partial 0 f) =
      ∑ k : Fin 2, T k.succ j (Current.partial k.succ f))
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) :
    Current.Conserved (current T X) :=
  fun f _ => current_conserved T hsym htrace hdiv X hX hK f

theorem conserved_of_columns (T : Fin 3 → Fin 3 → Test →ₗ[ℂ] ℂ)
    (hsym : ∀ i j f, T i j f = T j i f)
    (htrace : ∀ f, T 0 0 f = ∑ k : Fin 2, T k.succ k.succ f)
    (hdiv : ∀ j, Current.Conserved (fun i => T i j))
    (X : Point 2 → Fin 3 → ℂ) (hX : Temperate X) (hK : Killing X) :
    Current.Conserved (current T X) :=
  fun f hf => conserved_at T hsym htrace X hX hK f fun j =>
    hdiv j _ (weight_compact hX j hf)

end StressTensor.IsingIII.WardCharge.Observable.Local.Contract
end
