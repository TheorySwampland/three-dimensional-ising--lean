module

public import UniqueCFT.Analysis.Rigidity.Ward.AnnulusFlux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-! Apply continuous linear readouts to smooth shell integrals.
A coefficient identity away from the origin can be integrated
without imposing anything on values at the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Real

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Profile.Vector → ℝ} {R : ℝ}

theorem annulus_congr {g h : Profile.Vector → E} (χ : Profile.Vector → ℝ)
    (he : ∀ z, z ≠ 0 → g z = h z) (t : ℝ) : annulus χ g t = annulus χ h t := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  by_cases hz : z = 0
  · simp [hz]
  simp only [he z hz]

theorem annulus_map [CompleteSpace E] [CompleteSpace F] {g : Profile.Vector → E}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (L : E →L[ℝ] F) (t : ℝ) : L (annulus χ g t) = annulus χ (fun z => L (g z)) t := by
  rw [annulus,← L.integral_comp_comm (annulus_integrable hχ hg t),annulus]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => map_smul L _ _)

theorem annulus_apply [CompleteSpace F] {g : Profile.Vector → E →L[ℝ] F}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (t : ℝ) (v : E) :
    annulus χ g t v = annulus χ (fun z => g z v) t :=
  annulus_map hχ hg (ContinuousLinearMap.apply ℝ F v) t

theorem annulus_project [CompleteSpace E] [CompleteSpace F]
    {g : Profile.Vector → E →L[ℝ] F} (P : F →L[ℝ] E)
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (t : ℝ) (v : E) :
    annulus χ (fun z => P.comp (g z)) t v = P (annulus χ (fun z => g z v) t) := by
  have hc : ContinuousOn (fun z => P.comp (g z)) {z | z ≠ 0} :=
    (ContinuousLinearMap.compL ℝ E F E P).continuous.comp_continuousOn hg
  rw [annulus_apply hχ hc,annulus_map hχ (hg.clm_apply continuousOn_const)]
  rfl

theorem annulus_paired [CompleteSpace E] [CompleteSpace V] {g h : Profile.Vector → E}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hh : ContinuousOn h {z | z ≠ 0}) (L M : E →L[ℝ] V)
    {s : ℝ} (he : ∀ z, z ≠ 0 → exp (9*s) • L (g (exp s • z)) = M (h z)) (t : ℝ) :
    exp (6*s) • L (annulus χ g (s+t) - annulus χ g s) = M (annulus χ h t) := by
  let f (z : Profile.Vector) := exp (3*s) • g (exp s • z)
  have hf : ContinuousOn f {z | z ≠ 0} := continuousOn_const.smul
    (hg.comp (show Continuous (fun z : Profile.Vector => exp s • z) by fun_prop).continuousOn
      (fun _ hz => smul_ne_zero (exp_pos _).ne' hz))
  have hb : annulus χ g (s+t) - annulus χ g s = annulus χ f t :=
    sub_eq_iff_eq_add'.mpr (annulus_add hχ hg _ _)
  rw [hb,← smul_apply,annulus_map hχ hf,annulus_map hχ hh]
  apply annulus_congr
  intro z hz
  dsimp only [f]
  rw [smul_apply,map_smul,smul_smul,← exp_add,show 6*s + 3*s = 9*s by ring,he z hz]

end UniqueCFT.Rigidity.Ward
end
