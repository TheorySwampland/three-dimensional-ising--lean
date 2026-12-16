module

public import UniqueCFT.Analysis.Rigidity.Ward.Annulus
public import UniqueCFT.Analysis.Rigidity.Ward.Flux
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The annulus addition law follows from the averaged dilation law.
The latter is imposed only after integration against the radial test. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Set Real

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {χ : Profile.Vector → ℝ} {R : ℝ}

theorem annulus_add {g : Profile.Vector → E} (hχ : Profile.Cutoff χ R)
    (hg : ContinuousOn g {z | z ≠ 0}) (s t : ℝ) :
    annulus χ g (s+t) = annulus χ g s +
      ∫ z, (χ (exp (-t) • z) - χ z) • (exp (3*s) • g (exp s • z)) := by
  let F (z : Profile.Vector) :=
    (χ (exp (-(s+t)) • z) - χ z) • g z - (χ (exp (-s) • z) - χ z) • g z
  have he : (∫ z, F (exp s • z)) = ((exp s)^3)⁻¹ • ∫ z, F z := by
    simpa only [Profile.Vector,Module.finrank_pi,Fintype.card_fin] using
      Measure.integral_comp_smul_of_nonneg volume F (exp s) (hR := (exp_pos s).le)
  rw [← sub_eq_iff_eq_add',annulus,annulus,
    ← integral_sub (annulus_integrable hχ hg (s+t)) (annulus_integrable hχ hg s)]
  change (∫ z, F z) = _
  rw [← smul_inv_smul₀ (by positivity : (exp s)^3 ≠ 0) (∫ z, F z),← he,← integral_smul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  have hp : exp (3*s) = (exp s)^3 := by
    rw [show 3*s = s+s+s by ring,exp_add,exp_add]
    ring
  dsimp only [F]
  rw [smul_smul (exp (-(s+t))),smul_smul (exp (-s)),← exp_add,← exp_add,
    show -(s+t)+s = -t by ring,neg_add_cancel,exp_zero,one_smul,← sub_smul,
    sub_sub_sub_cancel_right,hp,smul_comm]

theorem annulus_flux [CompleteSpace E] {g : Profile.Vector → E →L[ℝ] E} {D : E →L[ℝ] E}
    (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (htw : ∀ s t, (∫ z, (χ (exp (-t) • z) - χ z) • (exp (3*s) • g (exp s • z))) =
      twist D D (annulus χ g t) s) :
    Flux D (annulus χ g) (∫ z, fderiv ℝ χ z (-z) • g z) := by
  refine ⟨fun s t x => ?_,fun x => ?_⟩
  · rw [annulus_add hχ hg,htw,add_apply]
  have hd := (annulus_derivative hχ hg).clm_apply (hasDerivAt_const (0:ℝ) x)
  rw [map_zero,add_zero] at hd
  exact hd

end UniqueCFT.Rigidity.Ward
end
