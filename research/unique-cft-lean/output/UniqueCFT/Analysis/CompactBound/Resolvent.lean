module

public import UniqueCFT.Analysis.CompactBound.Projection
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
import Mathlib.Tactic.Abel

/-! The inverse away from one compact spectral level. Removing its
orthogonal projection leaves a compact perturbation of a nonzero scalar.
The resulting continuous inverse vanishes on the removed eigenspace. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.CompactBound

open Module.End
open Real (exp exp_pos)
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {T : H →L[ℝ] H} {d : ℝ}

theorem proj_inner (T : H →L[ℝ] H) (d : ℝ) (x y : H) :
    ⟪proj T d x,y⟫ = ⟪x,proj T d y⟫ := by
  let := eigen_complete T (exp (-d))
  unfold proj
  exact Submodule.inner_starProjection_left_eq_right (eigenspace T.toLinearMap (exp (-d))) x y

theorem proj_id (T : H →L[ℝ] H) (d : ℝ) (x : H) :
    proj T d (proj T d x) = proj T d x :=
  proj_self (proj_eigen T d x)

theorem proj_apply (ht : T.IsSymmetric) (d : ℝ) (x : H) :
    proj T d (T x) = exp (-d) • proj T d x := by
  apply ext_inner_right ℝ
  intro y
  rw [proj_inner,ht.apply_clm,proj_eigen,real_inner_smul_right,
    real_inner_smul_left,proj_inner]

private theorem compact_inverse {K : H →L[ℝ] H} {b : ℝ}
    (hc : IsCompactOperator K) (hb : b ≠ 0)
    (hz : ∀ x, K x = b • x → x = 0) :
    ∃ U : H ≃L[ℝ] H, ∀ x, U x = K x - b • x := by
  have hm := (hc.hasEigenvalue_or_mem_resolventSet hb).resolve_left (by
    intro h
    obtain ⟨x,hx,hn⟩ := h.exists_hasEigenvector
    exact hn (hz x (mem_eigenspace_iff.mp hx)))
  rw [spectrum.mem_resolventSet_iff,← IsUnit.neg_iff] at hm
  refine ⟨ContinuousLinearEquiv.ofUnit hm.unit,fun x => ?_⟩
  change (-(algebraMap ℝ (H →L[ℝ] H) b-K)) x = _
  rw [neg_sub,sub_apply]
  rfl

structure Reduced (T : H →L[ℝ] H) (d : ℝ) (G : H →L[ℝ] H) : Prop where
  left : ∀ x, G (T x - exp (-d) • x) = x - proj T d x
  right : ∀ x, T (G x) - exp (-d) • G x = x - proj T d x
  erase : ∀ x, proj T d (G x) = 0
  erase' : ∀ x, G (proj T d x) = 0

theorem reduced (hc : IsCompactOperator T) (ht : T.IsSymmetric)
    (d : ℝ) : ∃ G : H →L[ℝ] H, Reduced T d G := by
  let P := proj T d
  let b := exp (-d)
  let Q := (1 : H →L[ℝ] H)-P
  let K := T.comp Q
  have hb : b ≠ 0 := (exp_pos _).ne'
  have hQ (x : H) : Q x = x-P x := rfl
  have hPQ (x : H) : P (Q x) = 0 := by
    rw [hQ,map_sub,show P (P x) = P x from proj_id T d x,sub_self]
  have hPT (x : H) : P (T x) = b • P x := proj_apply ht d x
  have hK (x : H) : K x = T x - b • P x := by
    rw [show K x = T (Q x) from rfl,hQ,map_sub]
    exact congrArg (T x - ·) (proj_eigen T d x)
  have hPK (x : H) : P (K x) = 0 := by
    rw [show K x = T (Q x) from rfl,hPT,hPQ,smul_zero]
  have hz (x : H) (hx : K x = b • x) : x = 0 := by
    have hp := hPK x
    rw [hx,map_smul] at hp
    have hp' := (smul_eq_zero.mp hp).resolve_left hb
    rw [hK,hp',smul_zero,sub_zero] at hx
    exact (proj_self (d := d) hx).symm.trans hp'
  obtain ⟨U,hU⟩ := compact_inverse (K := K) (hc.comp_clm Q) hb hz
  let G := (U.symm : H →L[ℝ] H).comp Q
  have hG (x : H) : K (G x) - b • G x = Q x := by
    rw [← hU]
    exact U.apply_symm_apply _
  have hPG (x : H) : P (G x) = 0 := by
    have he := congrArg P (hG x)
    rw [map_sub,hPK,map_smul,hPQ,zero_sub,neg_eq_zero] at he
    exact (smul_eq_zero.mp he).resolve_left hb
  refine ⟨G,?_,?_,hPG,?_⟩
  · intro x
    change G (T x - b • x) = Q x
    apply U.injective
    rw [hU,hG,hU,hK,hPQ,smul_zero,sub_zero,map_sub,show Q (T x) = _ from hQ (T x),hPT]
    rw [map_smul,show T (Q x) = K x from rfl,hK]
  · intro x
    have he := hG x
    rw [hK,hPG,smul_zero,sub_zero] at he
    exact he
  · intro x
    change U.symm (Q (P x)) = 0
    rw [hQ,show P (P x) = P x from proj_id T d x,sub_self,map_zero]

end UniqueCFT.CompactBound
end
