module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-! A linear differential equation with nilpotent homogeneous part
and constant forcing cannot return to zero at a second time unless
the forcing is zero. We use this directly on maps between two
successive coefficient spaces of a finite arc. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {τ : ℝ}

private theorem affine_zero (ht : τ ≠ 0) {f : ℝ → E} {v : E}
    (h₀ : f 0 = 0) (hτ : f τ = 0) (hd : ∀ t, HasDerivAt f v t) :
    ∀ t, f t = 0 := by
  let g (t : ℝ) := f t - t • v
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    simpa only [one_smul,sub_self] using! (hd t).sub ((hasDerivAt_id' t).smul_const v)
  have he (t) := is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt)
    (fun s => (hg s).deriv) t 0
  have hz := he τ
  simp only [g,hτ,h₀,zero_smul,sub_zero,zero_sub,neg_eq_zero] at hz
  have hv := (smul_eq_zero.mp hz).resolve_left ht
  intro t
  simpa only [g,hv,smul_zero,sub_zero,h₀] using he t

private theorem nil_zero (ht : τ ≠ 0) (D : E →L[ℝ] E) (n : ℕ)
    {f : ℝ → E} {v : E} (h₀ : f 0 = 0) (hτ : f τ = 0)
    (hz : ∀ t, (D^n) (f t) = 0) (hd : ∀ t, HasDerivAt f (v-D (f t)) t) :
    ∀ t, f t = 0 := by
  induction n generalizing f v with
  | zero => simpa only [pow_zero,one_apply_eq_self] using hz
  | succ n ih =>
    have he : ∀ t, D (f t) = 0 := by
      refine ih (f := D ∘ f) (v := D v) (by simp [h₀]) (by simp [hτ]) ?_ ?_
      · intro t
        rw [pow_succ] at hz
        exact hz t
      intro t
      have h := D.hasFDerivAt.comp_hasDerivAt t (hd t)
      rw [map_sub] at h
      exact h
    apply affine_zero ht h₀ hτ (v := v)
    intro t
    simpa only [he t,sub_zero] using hd t

theorem nilpotent_return {A : E →L[ℝ] E} {D : F →L[ℝ] F}
    {Y : ℝ → E →L[ℝ] F} {V : E →L[ℝ] F}
    (ht : τ ≠ 0) (hA : IsNilpotent A) (hD : IsNilpotent D)
    (h₀ : Y 0 = 0) (hτ : Y τ = 0)
    (hd : ∀ t x, HasDerivAt (fun s => Y s x) (V x + Y t (A x) - D (Y t x)) t) :
    V = 0 ∧ ∀ t, Y t = 0 := by
  obtain ⟨n,hn⟩ := hA
  obtain ⟨m,hm⟩ := hD
  have hz (k : ℕ) : ∀ x, (A^k) x = 0 → ∀ t, Y t x = 0 := by
    induction k with
    | zero =>
      intro x hx
      rw [pow_zero,one_apply_eq_self] at hx
      simp [hx]
    | succ k ih =>
      intro x hx
      rw [pow_succ,mul_apply_eq_comp] at hx
      refine nil_zero ht D m (v := V x) (by simp [h₀]) (by simp [hτ])
        (fun _ => by simp [hm]) ?_
      intro t
      simpa only [ih (A x) hx t,add_zero] using hd t x
  have hy (t : ℝ) : Y t = 0 := ContinuousLinearMap.ext fun x => hz n x (by simp [hn]) t
  refine ⟨ContinuousLinearMap.ext fun x => ?_,hy⟩
  have h := hd 0 x
  simp only [hy,zero_apply,add_zero,map_zero,sub_zero] at h
  exact h.unique (hasDerivAt_const _ _)

end UniqueCFT.Rigidity.Ward
end
