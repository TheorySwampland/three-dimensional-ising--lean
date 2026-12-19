module

public import UniqueCFT.Conformal.Modular.Local
public import UniqueCFT.Analysis.Modular.Logarithm.Strip
public import UniqueCFT.Analysis.Modular.Periodic.Puncture
import Mathlib.Tactic.Linarith

/-! Projection onto the closed complex vacuum orbit of a modular-invariant
subalgebra restricts to real orthogonal projection on the standard subspace.
Only the ambient algebra and its commutant need a cyclic vacuum. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Modular

open Complex ClosedSubmodule UniqueCFT.Modular
open UniqueCFT.Modular.Logarithm (power power_analytic power_le power_real power_top)
open UniqueCFT.Geometry.Wedge (conjugate)
open scoped Real InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem zero_of_square {u v : ℂ} (hu : u.re = 0) (hv : v.im = 0)
    (he : u * u = v * v) : u = 0 := by
  have hs := congrArg Complex.re he
  rw [Complex.mul_re, Complex.mul_re, hu, hv] at hs
  refine Complex.ext hu ?_
  change u.im = 0
  by_contra hn
  nlinarith only [hs, sq_pos_of_ne_zero hn, sq_nonneg v.re]

/-- Orthogonality in the real scalar product along a modular orbit
already forces complex orthogonality at time zero. -/
theorem orthogonal {S : StandardSubspace E} {x y : E}
    (hx : x ∈ S.toClosedSubmodule) (hy : y ∈ S.toClosedSubmodule)
    (ho : ∀ t, ⟪x, motion S t y⟫_ℝ = 0) : ⟪x, y⟫_ℂ = 0 := by
  let v := motion S (-1) y
  have hv : v ∈ S.toClosedSubmodule := motion_mem hy _
  have hg := Graph.fixed hv
  let F := fun z : ℂ => ⟪x, power S v z⟫_ℂ
  have hd : DifferentiableOn ℂ F Borchers.interior :=
    (innerSL ℂ x).differentiable.comp_differentiableOn (power_analytic hg).1
  have hc : ContinuousOn F Borchers.strip :=
    (innerSL ℂ x).continuous.comp_continuousOn (power_analytic hg).2
  have hb (z : ℂ) (hz : z ∈ Borchers.strip) : ‖F z‖ ≤ ‖x‖ * ‖v‖ := by
    refine (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    simpa only [max_self] using power_le hg hz
  have hl (t : ℝ) : (F t).re = 0 := by
    rw [show F t = ⟪x, power S v t⟫_ℂ from rfl, power_real hg, ← inner_real_eq_re_inner]
    unfold v
    rw [← motion_add]
    exact ho _
  have hu (t : ℝ) : (F (t + π * I)).im = 0 := by
    unfold F
    rw [power_top hg]
    exact mem_symplComp_iff.mp (polar_mem (motion_mem hv t)) _ hx
  -- Squaring makes both edges real. The shift by one avoids the puncture.
  have he := strip_real_constant (F := fun z => F z * F z)
    (hd.mul hd) ((hc.mul hc).mono Borchers.punctured_le)
    (C := (‖x‖ * ‖v‖) * (‖x‖ * ‖v‖))
    (fun z h₁ h₂ _ => by
      rw [norm_mul]
      have h := hb z ⟨h₁,h₂⟩
      exact mul_le_mul h h (norm_nonneg _) ((norm_nonneg _).trans h))
    (fun t _ => by rw [Complex.mul_im, hl, zero_mul, mul_zero, add_zero])
    (fun t => by rw [Complex.mul_im, hu, mul_zero, zero_mul, add_zero])
    1 one_ne_zero
  have hz := zero_of_square (hl 1) (hu 1) (he.1.trans he.2.symm)
  unfold F at hz
  rw [power_real hg] at hz
  unfold v at hz
  rwa [← motion_add, add_neg_cancel, motion_zero] at hz

variable {M N : VonNeumannAlgebra E} {Ω : E} {P : E →L[ℂ] E}

theorem local_invariant (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω)
    (hinv : ∀ t : ℝ, conjugate (UniqueCFT.Modular.unitary (standard h h') t) N ≤ N)
    {y : E} (hy : y ∈ localSpace N Ω) (t : ℝ) :
    motion (standard h h') t y ∈ localSpace N Ω := by
  have hm := (localSpace_covariant (UniqueCFT.Modular.unitary (standard h h') t) N Ω y).mp hy
  rw [unitary_vacuum h h'] at hm
  exact localSpace_mono (hinv t) Ω hm

theorem local_subset (N : VonNeumannAlgebra E) (Ω : E) :
    (localSpace N Ω : Set E) ⊆ ((complexOrbit N Ω).topologicalClosure : Set E) := by
  change closure (realOrbit N Ω : Set E) ⊆ closure (complexOrbit N Ω : Set E)
  apply closure_mono
  rintro _ ⟨A,hA,_,rfl⟩
  exact ⟨A,hA,rfl⟩

/-- The projection onto the complex orbit agrees on the ambient real
space with the real projection onto the subalgebra's local space. -/
theorem project_eq (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hinv : ∀ t : ℝ, conjugate (UniqueCFT.Modular.unitary (standard h h') t) N ≤ N)
    (x : E) (hx : x ∈ localSpace M Ω) :
    (complexOrbit N Ω).topologicalClosure.starProjection x = proj (localSpace N Ω) x := by
  let r := x - proj (localSpace N Ω) x
  have hr : r ∈ (standard h h').toClosedSubmodule :=
    (localSpace M Ω).sub_mem hx (localSpace_mono hn Ω (proj_mem _ _))
  have ho (y : E) (hy : y ∈ localSpace N Ω) : ⟪r, y⟫_ℂ = 0 := by
    refine orthogonal hr (localSpace_mono hn Ω hy) fun t => ?_
    exact Submodule.starProjection_inner_eq_zero x _
      (show motion (standard h h') t y ∈ (localSpace N Ω).toSubmodule from
        local_invariant h h' hinv hy t)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (local_subset N Ω (proj_mem _ _)) ?_
  intro z hz
  have hc : IsClosed {y : E | ⟪r, y⟫_ℂ = 0} :=
    isClosed_eq (continuous_const.inner continuous_id) continuous_const
  change z ∈ closure (complexOrbit N Ω : Set E) at hz
  refine closure_minimal ?_ hc hz
  rintro _ ⟨A,hA,rfl⟩
  obtain ⟨hu,hv⟩ := split_vacuum hA Ω
  obtain ⟨v,hv,he⟩ := mem_mulI_iff.mp hv
  have hsum := ho _ hu
  have hdiff : ⟪r, A Ω - star A Ω⟫_ℂ = 0 := by
    rw [he, inner_smul_right, ho v hv, mul_zero]
  rw [inner_sub_right] at hdiff
  rw [inner_add_right, ← sub_eq_zero.mp hdiff, ← two_mul] at hsum
  exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero

theorem project_local (h : Cyclic M Ω) (h' : Cyclic M.commutant Ω) (hn : N ≤ M)
    (hinv : ∀ t : ℝ, conjugate (UniqueCFT.Modular.unitary (standard h h') t) N ≤ N)
    (hp : P = (complexOrbit N Ω).topologicalClosure.starProjection)
    (x : E) (hx : x ∈ localSpace M Ω) : P x ∈ localSpace N Ω := by
  rw [hp, project_eq h h' hn hinv x hx]
  exact proj_mem _ _

end StressTensor.IsingIII.Generation.Modular
end
