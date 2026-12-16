module

public import UniqueCFT.Analysis.Modular.Borchers.Puncture

/-!
# Borchers' commutation relations

Only positive-energy boundary values, the adjoint relation and
half-sided invariance of the standard real subspace enter the proof.
The group law is unnecessary for this form of the argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Modular

open Complex
open scoped InnerProductSpace ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

namespace Borchers

open scoped Real

variable {V : ℂ → E →L[ℂ] E} {S : StandardSubspace E}

/-- For an unpunctured strip the lower formula extends across zero
by strong continuity. -/
theorem Family.full (h : Family V strip) (hs : Sides S V) (t : ℝ) (x : E) :
    V t (motion S t x) = motion S t (polar S (V (π * I) (polar S x))) ∧
    V (t + π * I) (motion S t x) = motion S t (V (π * I) x) := by
  have he := (h.restrict punctured_le).half_sided S hs.lower hs.upper
  constructor
  · have hc : Continuous (fun t : ℝ => V t (motion S t x)) := by
      have hh := h.continuous_apply ((motion_continuous S x).comp continuous_re).continuousOn
      exact hh.comp_continuous continuous_ofReal (fun _ => ⟨le_rfl, Real.pi_pos.le⟩)
    exact (dense_compl_singleton (0 : ℝ)).induction (fun u hu => (he u hu x).1)
      (isClosed_eq hc (motion_continuous S _)) t
  · rcases eq_or_ne t 0 with rfl | ht
    · rw [ofReal_zero, zero_add, motion_zero, motion_zero]
    exact (he t ht x).2

/-- Strong positive-energy continuation with adjoint boundary values. -/
structure Positive (A : ℂ → E →L[ℂ] E) : Prop where
  hol : ∀ x, DifferentiableOn ℂ (fun z => A z x) {z : ℂ | 0 < z.im}
  cont : ∀ x, ContinuousOn (fun z => A z x) {z : ℂ | 0 ≤ z.im}
  contract : ∀ z : ℂ, 0 ≤ z.im → ∀ x, ‖A z x‖ ≤ ‖x‖
  adjoint : ∀ t : ℝ, (A t).adjoint = A (-t)

variable {A : ℂ → E →L[ℂ] E} {a : ℝ}

namespace Positive

variable (h : Positive A)
include h

/-- Exponentiating modular time maps the open strip to the upper
half-plane, with the two real rays as boundary. -/
theorem strip_family (ha : 0 ≤ a) : Family (fun z => A (exp z * a)) strip := by
  have maps (z : ℂ) (hz : z ∈ strip) : 0 ≤ (exp z * a).im := by
    rw [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, exp_im]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le
      (Real.sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2)) ha
  refine ⟨fun x => ?_, fun x => (h.cont x).comp (by fun_prop :
    ContinuousOn (fun z : ℂ => exp z * a) strip) maps, fun z hz => h.contract _ (maps z hz)⟩
  rcases ha.eq_or_lt with he | hp
  · subst a
    simp only [ofReal_zero, mul_zero]
    exact differentiableOn_const _
  refine (h.hol x).comp (by fun_prop :
    DifferentiableOn ℂ (fun z : ℂ => exp z * a) interior) fun z hz => ?_
  change 0 < (exp z * a).im
  rw [mul_im, ofReal_im, ofReal_re, mul_zero, zero_add, exp_im]
  exact mul_pos (mul_pos (Real.exp_pos _)
    (Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2)) hp

variable (hs : ∀ a : ℝ, 0 ≤ a → ∀ x ∈ S.toClosedSubmodule, A a x ∈ S.toClosedSubmodule)
include hs

theorem strip_sides (ha : 0 ≤ a) : Sides S (fun z => A (exp z * a)) := by
  constructor
  · intro t _ x hx
    rw [← ofReal_exp, ← ofReal_mul]
    exact hs _ (mul_nonneg (Real.exp_pos _).le ha) x hx
  · intro t x hx
    rw [exp_add, exp_pi_mul_I, mul_neg_one, neg_mul, ← ofReal_exp, ← ofReal_mul,
      ← h.adjoint]
    refine ClosedSubmodule.mem_symplComp_iff.mpr fun y hy => ?_
    rw [ContinuousLinearMap.adjoint_inner_right]
    exact ClosedSubmodule.mem_symplComp_iff.mp hx _ (hs _ (mul_nonneg (Real.exp_pos _).le ha) y hy)

theorem relations (ha : 0 ≤ a) (s : ℝ) (x : E) :
    A (Real.exp s * a : ℝ) (motion S s x) = motion S s (polar S (A (-a) (polar S x))) ∧
    A (-(Real.exp s * a : ℝ)) (motion S s x) = motion S s (A (-a) x) := by
  simpa only [exp_add, exp_pi_mul_I, mul_neg_one, neg_mul, one_mul, ofReal_neg,
    ofReal_mul, ofReal_exp] using (h.strip_family ha).full (h.strip_sides hs ha) s x

theorem reflection_nonneg (ha : 0 ≤ a) (x : E) :
    polar S (A a x) = A (-a) (polar S x) := by
  have he := (h.relations hs ha 0 x).1
  rw [Real.exp_zero, one_mul, motion_zero, motion_zero] at he
  rw [he, polar_twice]

/-- The modular conjugation reverses the real parameter. -/
theorem reflection (a : ℝ) (x : E) :
    polar S (A a x) = A (-a) (polar S x) := by
  rcases le_total 0 a with ha | ha
  · exact h.reflection_nonneg hs ha x
  have he := h.reflection_nonneg hs (neg_nonneg.mpr ha) (polar S x)
  rw [ofReal_neg, neg_neg, polar_twice] at he
  rw [← he, polar_twice]

/-- Additive modular time acts by positive dilations. -/
theorem scale_exp (s a : ℝ) (x : E) :
    motion S s (A a x) = A (Real.exp s * a : ℝ) (motion S s x) := by
  rcases le_total 0 a with ha | ha
  · rw [(h.relations hs ha s x).1, ← h.reflection hs a x, polar_twice]
  have he := (h.relations hs (neg_nonneg.mpr ha) s x).2
  simp only [mul_neg, ofReal_neg, neg_neg] at he
  exact he.symm

/-- Multiplicative form of the Borchers relation. -/
theorem scale {r : ℝ} (hr : 0 < r) (a : ℝ) (x : E) :
    motion S (Real.log r) (A a x) = A (r * a : ℝ) (motion S (Real.log r) x) := by
  rw [h.scale_exp hs, Real.exp_log hr]

end Positive
end Borchers

end UniqueCFT.Modular
end
