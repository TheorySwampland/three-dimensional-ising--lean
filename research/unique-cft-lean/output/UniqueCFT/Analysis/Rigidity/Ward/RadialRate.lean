module

public import UniqueCFT.Analysis.Rigidity.Ward.RadialBoundary
public import UniqueCFT.Analysis.Rigidity.Ward.AnnulusFlux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The logarithmic derivative can be read on the fixed unit annulus.
A bounded linear evaluation may be applied before integration. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Real

variable {X W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {χ : Position → ℝ} {R : ℝ}
    {g : Position → X}

theorem radial_rate (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0}) (s : ℝ) :
    Integrable (fun z => fderiv ℝ χ z (-z) • g (exp s • z)) ∧
      HasDerivAt (annulus χ g) ((exp s)^3 • ∫ z, fderiv ℝ χ z (-z) • g (exp s • z)) s := by
  obtain ⟨hi,hd⟩ := annulus_rate hχ hg s
  have he := hi.comp_smul (exp_pos s).ne'
  rw [integral_shift_scale _ 0 (exp_pos s)] at hd
  simp only [Annulus.rate,zero_add,exp_neg,inv_smul_smul₀ (exp_pos s).ne'] at he hd
  exact ⟨he,hd⟩

theorem radial_rate_map [CompleteSpace X] [CompleteSpace W] (hχ : Profile.Cutoff χ R)
    (hg : ContinuousOn g {z | z ≠ 0}) (L : X →L[ℝ] W) (s : ℝ) :
    L (deriv (annulus χ g) s) =
      (exp s)^3 • ∫ z, fderiv ℝ χ z (-z) • L (g (exp s • z)) := by
  obtain ⟨hi,hd⟩ := radial_rate hχ hg s
  rw [hd.deriv,map_smul,← L.integral_comp_comm hi]
  simp only [map_smul]

theorem radial_rate_apply [CompleteSpace X] {k : Position → X →L[ℝ] X}
    (hχ : Profile.Cutoff χ R) (hk : ContinuousOn k {z | z ≠ 0}) (s : ℝ) (v : X) :
    deriv (annulus χ k) s v = (exp s)^3 • ∫ z, fderiv ℝ χ z (-z) • k (exp s • z) v :=
  radial_rate_map hχ hk (ContinuousLinearMap.apply ℝ X v) s

theorem radial_commutator [CompleteSpace X] {k : Position → X →L[ℝ] X}
    {D S : X →L[ℝ] X} (hχ : Profile.Cutoff χ R) (hk : ContinuousOn k {z | z ≠ 0})
    (hf : Flux D (annulus χ k) S) (s : ℝ) (v : X) :
    (exp s)^3 • (∫ z, fderiv ℝ χ z (-z) • k (exp s • z) v) +
      (D (annulus χ k s v) - annulus χ k s (D v)) = S v := by
  have h := (radial_rate hχ hk s).2.clm_apply (hasDerivAt_const s v)
  rw [map_zero,add_zero] at h
  have he := h.unique (hf.radial s v)
  rw [← radial_rate_apply hχ hk,(radial_rate hχ hk s).2.deriv,he]
  exact hf.commutator s v

end UniqueCFT.Rigidity.Ward
end
