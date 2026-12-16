module

public import UniqueCFT.Conformal.Radial.Primary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith

/-! Finite differences of a sphere matrix coefficient are exactly
zero once the order exceeds the difference of radial exponents.
Each derivative raises the energy of the inserted mode. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial.Difference

open QFTInfra.Foundation Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

def step {E : Type*} [AddCommGroup E] (f : ℝ → E) : ℕ → ℝ → E
  | 0 => f
  | n+1 => fun t => step f n (t+1) - step f n t

theorem map {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module ℝ E] [Module ℝ F] (A : E →ₗ[ℝ] F) (f : ℝ → E) (n : ℕ) (t : ℝ) :
    A (step f n t) = step (fun s => A (f s)) n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [step,map_sub,ih,ih,step]

theorem scale (f : ℝ → ℝ) (n : ℕ) (t b : ℝ) :
    step (fun s => b*f s) n t = b * step f n t := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => simp only [step,ih,mul_sub]

theorem congr {E : Type*} [AddCommGroup E] {f g : ℝ → E} {n : ℕ} {t : ℝ}
    (h : ∀ s ∈ Icc t (t+n), f s = g s) : step f n t = step g n t := by
  induction n generalizing t with
  | zero => exact h t ⟨le_rfl,by simp⟩
  | succ n ih =>
    rw [step,step]
    apply congrArg₂ (· - ·)
    · exact ih fun s hs => h s (by rw [Nat.cast_succ]; constructor <;> linarith [hs.1,hs.2])
    · exact ih fun s hs => h s (by rw [Nat.cast_succ]; constructor <;> linarith [hs.1,hs.2])

theorem deriv {f g : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (h : ∀ s ∈ Icc t (t+n), HasDerivAt f (g s) s) :
    HasDerivAt (step f n) (step g n t) t := by
  induction n generalizing t with
  | zero => exact h t ⟨le_rfl,by simp⟩
  | succ n ih =>
    have ha := ih (t := t+1) (fun s hs => h s
      (by rw [Nat.cast_succ]; constructor <;> linarith [hs.1,hs.2]))
    have hb := ih (t := t) (fun s hs => h s
      (by rw [Nat.cast_succ]; constructor <;> linarith [hs.1,hs.2]))
    have hh := ha.comp t ((hasDerivAt_id' t).add_const 1)
    rw [mul_one] at hh
    exact hh.sub hb

theorem lower {f g : ℝ → ℝ} {n : ℕ} {t : ℝ}
    (h : ∀ s ∈ Icc t (t+↑(n+1:ℕ)), HasDerivAt f (g s) s)
    (hz : ∀ s ∈ Icc t (t+1), step g n s = 0) : step f (n+1) t = 0 := by
  have he (s : ℝ) (hs : s ∈ Icc t (t+1)) : HasDerivAt (step f n) 0 s := by
    rw [← hz s hs]
    exact deriv fun r hr => h r (by rw [Nat.cast_succ]; constructor <;>
      linarith [hr.1,hr.2,hs.1,hs.2])
  have hh : ContinuousOn (step f n) (Icc t (t+1)) :=
    fun s hs => (he s hs).continuousAt.continuousWithinAt
  rw [step,sub_eq_zero]
  exact constant_of_has_deriv_right_zero hh
    (fun s hs => (he s (mem_Icc_of_Ico hs)).hasDerivWithinAt) _
    (right_mem_Icc.mpr (le_add_of_nonneg_right zero_le_one))

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d e : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hcf : IsConformalField μ Δ) {u w : Space μ} {v : Point 2}

theorem pairing (hu : Mode hcf.1 d u) (hw : Mode hcf.1 e w)
    {n : ℕ} {t : ℝ} (he : d < e+n) (hv : ∀ s ∈ Icc t (t+n), radius (s • v) < 1) :
    step (fun s : ℝ => ⟪u,fieldAt hμ hcf.1 e w (s • v)⟫) n t = 0 := by
  induction n generalizing e w t with
  | zero =>
    exact mode_high hμ hcf hu hw (hv t ⟨le_rfl,by simp⟩) (by simpa using he)
  | succ n ih =>
    let z := descendant hμ hcf.1 e v w
    apply lower (g := fun s => ⟪u,fieldAt hμ hcf.1 (e+1) z (s • v)⟫)
    · intro s hs
      have h := (fieldAt_derivative hμ hcf hw (hv s hs) v).scomp_of_eq s
        ((hasDerivAt_id' s).sub_const s) (sub_self s).symm
      rw [one_smul] at h
      refine ((innerSL ℝ u).hasFDerivAt.comp_hasDerivAt s h).congr_of_eventuallyEq ?_
      exact Eventually.of_forall fun t => by
        simp only [Function.comp_apply,innerSL_apply_apply,sub_smul,add_sub_cancel]
    · intro s hs
      have hn : d < e+1+(n:ℝ) := by rw [Nat.cast_succ] at he; linarith
      exact ih (descendant_mode hμ hcf hw v) hn
        (fun r hr => hv r (by rw [Nat.cast_succ]; constructor <;>
          linarith [hs.1,hs.2,hr.1,hr.2]))

end UniqueCFT.Radial.Difference
end
