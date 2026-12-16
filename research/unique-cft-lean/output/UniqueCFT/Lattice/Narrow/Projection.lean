module

public import UniqueCFT.Lattice.Narrow.Union
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! A bounded planar set admitting a real coordinate with Lipschitz
inverse has a rectifiable cover. The inverse extends across all gaps
of the projected set at once. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Narrow.CurveCover

open Set Metric

variable {A : Set ℂ} {p : ℂ → ℝ}

theorem of_projection (hb : Bornology.IsBounded A) (hp : Continuous p)
    (hi : ∀ z ∈ A, ∀ w ∈ A, dist z w ≤ 6 * |p z - p w|) : CurveCover A := by
  have hinj : InjOn p A := by
    intro z hz w hw he
    have hu := hi z hz w hw
    rw [he,sub_self,abs_zero,mul_zero] at hu
    exact dist_eq_zero.mp (le_antisymm hu dist_nonneg)
  have hl : LipschitzOnWith 6 (Function.invFunOn p A) (p '' A) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨z,hz,rfl⟩ _ ⟨w,hw,rfl⟩
    rw [hinj.leftInvOn_invFunOn hz,hinj.leftInvOn_invFunOn hw,Real.dist_eq]
    simpa using hi z hz w hw
  obtain ⟨g,hg,he⟩ := hl.extend_finite_dimension
  have hh := (hb.isCompact_closure.image hp).isBounded
  obtain ⟨r,hr⟩ := isBounded_iff_forall_norm_le.mp hh
  refine ⟨g,-|r|,|r|,neg_le_self (abs_nonneg r),
    hg.comp_boundedVariationOn (BoundedVariationOn.id_Icc _ _),?_⟩
  intro z hz
  have hu := hr (p z) (mem_image_of_mem p (subset_closure hz))
  rw [Real.norm_eq_abs] at hu
  exact ⟨p z,abs_le.mp (hu.trans (le_abs_self _)),
    (he (mem_image_of_mem p hz)).symm.trans (hinj.leftInvOn_invFunOn hz)⟩

end UniqueCFT.Narrow.CurveCover
end
