module

public import UniqueCFT.Analysis.Rigidity.Velocity.FaceTube
public import UniqueCFT.Analysis.Rigidity.Velocity.ProjectMixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module

/-! In the projection construction it suffices to pay for the
normal discrepancy of a local affine model. A bounded tangential
discrepancy is absorbed by a much smaller increase of the tube. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Velocity.Face

open Set
open scoped RealInnerProductSpace Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {N : Submodule ℝ E} {q u w x y : E}
    {ε C D t a k r δ : ℝ} {F : E → ℝ} {S : Set E} {U : E → E} {G : Finset ℝ}

theorem move_affine (hε : 0 ≤ ε) (he : ε ≤ 1/2)
    (hg : ‖gradient F y-N.starProjection (gradient F y)‖ ≤ ε*‖fderiv ℝ F y‖)
    (hq : q ∈ Nᗮ) (ht : 1 ≤ t) (hb : 2*D ≤ (t-1)*‖y‖) (hD : ‖q‖ ≤ D)
    (hu : k • (y-x)+w ∈ tube F C a y) :
    (t*k) • (y-x)+(t • w+q) ∈ tube F (t*C+(t-1)) (t*a+2*ε*D) y := by
  obtain ⟨v,hv,hv'⟩ := (move_tube hε he hg hq ht
    ((mul_le_mul_of_nonneg_left hD zero_le_two).trans hb) hu).2
  rw [← smul_smul,← add_assoc,← smul_add]
  exact ⟨v,hv,hv'.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hD (mul_nonneg zero_le_two hε)))⟩

theorem move_window (hε : 0 ≤ ε) (he : ε ≤ 1/2) (hq : q ∈ Nᗮ)
    (ht : 1 ≤ t) (hD : ‖q‖ ≤ D)
    (hg : ∀ y ∈ S, ‖y-x‖ < 2*r →
      ‖gradient F y-N.starProjection (gradient F y)‖ ≤ ε*‖fderiv ℝ F y‖ ∧
      2*D ≤ (t-1)*‖y‖)
    (hu : u ∈ Pass.window (tube F C a) S r k x) :
    t • u+q ∈ Pass.window (tube F (t*C+(t-1)) (t*a+2*ε*D)) S r (t*k) x := by
  intro hx y hy hr
  exact move_affine hε he (hg y hy hr).1 hq ht (hg y hy hr).2 hD (hu hx y hy hr)

def Aligned (F : E → ℝ) (S : Set E) (C a ε t D r k δ : ℝ) (U : E → E) (x : E) :=
  ∃ (N : Submodule ℝ E) (w : E),
    ‖N.starProjection (U x-t • w)‖ ≤ δ*r ∧
    ‖Nᗮ.starProjection (U x-t • w)‖ ≤ D ∧
    ∀ y ∈ S, ‖y-x‖ < 4*r →
      ‖gradient F y-N.starProjection (gradient F y)‖ ≤ ε*‖fderiv ℝ F y‖ ∧
      2*D ≤ (t-1)*‖y‖ ∧ k • (y-x)+w ∈ tube F C a y

theorem Aligned.fit (h : Aligned F S C a ε t D r k δ U x)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2) (ht : 1 ≤ t) :
    ∃ w, ‖U x-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 4*r →
      (t*k) • (y-x)+w ∈ tube F (t*C+(t-1)) (t*a+2*ε*D) y := by
  obtain ⟨N,w,hm,hD,hg⟩ := h
  let q := Nᗮ.starProjection (U x-t • w)
  have hq : q ∈ Nᗮ := Nᗮ.starProjection_apply_mem _
  refine ⟨t • w+q,?_,fun y hy hr => ?_⟩
  · have hh : N.starProjection (U x-t • w)+q = U x-t • w :=
      N.starProjection_add_starProjection_orthogonal _
    rwa [← sub_sub,← hh,add_sub_cancel_right]
  obtain ⟨hy',hb,hu⟩ := hg y hy hr
  exact move_affine hε he hy' hq ht hb hD hu

theorem normal_fits (hε : 0 ≤ ε) (he : ε ≤ 1/2) (ht : 1 ≤ t)
    (h : ∀ x ∈ S, Aligned F S C a ε t D r k δ U x) :
    Pass.Fits (tube F (t*C+(t-1)) (t*a+2*ε*D)) S r (t*k) δ U :=
  fun x hx => (h x hx).fit hε he ht

theorem normal_mixed (hε : 0 ≤ ε) (he : ε ≤ 1/2) (ht : 1 ≤ t)
    (h : ∀ x ∈ S, ∃ k ∈ G, Aligned F S C a ε t D r k δ U x) :
    Pass.Mixed (tube F (t*C+(t-1)) (t*a+2*ε*D)) S r (G.image (fun k => t*k)) δ U := by
  intro x hx
  obtain ⟨k,hk,hu⟩ := h x hx
  exact ⟨t*k,Finset.mem_image_of_mem _ hk,hu.fit hε he ht⟩

theorem normal_range (k₀ K : ℝ) (hε : 0 ≤ ε) (he : ε ≤ 1/2) (ht : 1 ≤ t)
    (h : ∀ x ∈ S, ∃ k ∈ Icc k₀ K, Aligned F S C a ε t D r k δ U x) :
    ∀ x ∈ S, ∃ k ∈ Icc (t*k₀) (t*K), ∃ w, ‖U x-w‖ ≤ δ*r ∧ ∀ y ∈ S, ‖y-x‖ < 4*r →
      k • (y-x)+w ∈ tube F (t*C+(t-1)) (t*a+2*ε*D) y := by
  intro x hx
  obtain ⟨k,hk,hu⟩ := h x hx
  have hp := zero_le_one.trans ht
  exact ⟨t*k,⟨mul_le_mul_of_nonneg_left hk.1 hp,mul_le_mul_of_nonneg_left hk.2 hp⟩,
    hu.fit hε he ht⟩

end UniqueCFT.Rigidity.Velocity.Face
end
