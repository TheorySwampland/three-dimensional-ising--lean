module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Abel

/-! Linear flow of a logarithmic scale generator. Conjugation can
have different input and output spaces, as happens when differentiating
an arc and lowering its coefficient order. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

def flow (A : E →L[ℝ] E) (s : ℝ) := NormedSpace.exp (s • A)

omit [CompleteSpace E] in
@[simp] theorem flow_zero (A : E →L[ℝ] E) : flow A 0 = 1 := by
  rw [flow,zero_smul,NormedSpace.exp_zero]

theorem flow_add (A : E →L[ℝ] E) (s t : ℝ) : flow A (s+t) = flow A s * flow A t := by
  rw [flow,add_smul]
  exact NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ)
    (((Commute.refl A).smul_left s).smul_right t)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)
    ((NormedSpace.expSeries_radius_eq_top ℝ (E →L[ℝ] E)).symm ▸ edist_lt_top _ _)

theorem flow_apply (A : E →L[ℝ] E) (s t : ℝ) (x : E) :
    flow A (s+t) x = flow A s (flow A t x) := by
  rw [flow_add]
  rfl

@[simp] theorem flow_cancel (A : E →L[ℝ] E) (s : ℝ) (x : E) :
    flow A (-s) (flow A s x) = x := by
  rw [← flow_apply,neg_add_cancel,flow_zero,one_apply_eq_self]

@[simp] theorem flow_cancel' (A : E →L[ℝ] E) (s : ℝ) (x : E) :
    flow A s (flow A (-s) x) = x := by
  rw [← flow_apply,add_neg_cancel,flow_zero,one_apply_eq_self]

theorem flow_deriv (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (flow A) (flow A t * A) t :=
  hasDerivAt_exp_smul_const A t

theorem flow_deriv' (A : E →L[ℝ] E) (t : ℝ) :
    HasDerivAt (flow A) (A * flow A t) t :=
  hasDerivAt_exp_smul_const' A t

theorem flow_vector (A : E →L[ℝ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s => flow A s x) (flow A t (A x)) t := by
  have h := (flow_deriv A t).clm_apply (hasDerivAt_const t x)
  rw [map_zero,add_zero] at h
  exact h

def twist (A : E →L[ℝ] E) (D : F →L[ℝ] F) (L : E →L[ℝ] F) (s : ℝ) : E →L[ℝ] F :=
  (flow D (-s)).comp (L.comp (flow A s))

omit [CompleteSpace E] [CompleteSpace F] in
theorem twist_apply (A : E →L[ℝ] E) (D : F →L[ℝ] F) (L : E →L[ℝ] F) (s : ℝ) (x : E) :
    twist A D L s x = flow D (-s) (L (flow A s x)) := rfl

omit [CompleteSpace E] [CompleteSpace F] in
@[simp] theorem twist_zero (A : E →L[ℝ] E) (D : F →L[ℝ] F) (L : E →L[ℝ] F) :
    twist A D L 0 = L := by
  ext x
  simp [twist_apply]

theorem twist_vector (A : E →L[ℝ] E) (D : F →L[ℝ] F) (L : E →L[ℝ] F) (t : ℝ) (x : E) :
    HasDerivAt (fun s => twist A D L s x)
      (twist A D L t (A x) - D (twist A D L t x)) t := by
  have h := (flow_deriv' D (-t)).scomp t (hasDerivAt_id' t).neg
  have ht := h.clm_apply (L.hasFDerivAt.comp_hasDerivAt t (flow_vector A t x))
  rw [neg_one_smul,neg_apply,neg_add_eq_sub] at ht
  exact ht

end UniqueCFT.Rigidity.Ward
end
