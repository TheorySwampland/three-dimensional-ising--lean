module

public import UniqueCFT.Analysis.Rigidity.Ward.IntegrandMotion
public import UniqueCFT.Analysis.Rigidity.Ward.Partial
import Mathlib.Tactic.Abel

/-! The velocity applied to the clipped kernel splits into the
derivative in the old variables, a divergence in the extra variable,
the slot drive, and the two boundary terms. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff separation)

variable {ι E V : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ ζ : Position → ℝ} {r s ε S : ℝ} {x : Config ι}
    {D : E →L[ℝ] E} {w : E} {K : Kernel (Option ι) E V}

theorem clipped_motion (Y : Velocity) (hk : WardLaw D K) (hK : RegularKernel K)
    (hl : ∀ y ∈ (separation (Option ι)).region, Slots K y)
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (he : 0 < ε) (hs : 0 < S) (hw : D w = 0)
    (hx : x ∈ clear ι r ε) (hr : ‖x‖+r*ε ≤ S) (v : ι → E) (z : Position) :
    fderiv ℝ (fun y => clipped χ ζ ε S K w y v z) x (Y.motion x) +
      (fderiv ℝ (clipped χ ζ ε S K w x v) z (Y.field z) +
        (3*Y.scale z) • clipped χ ζ ε S K w x v z) =
      driveAt Y D x (fun u => clipped χ ζ ε S K w x u z) v -
        (∑ i, fluxTerm Y χ ε K w x v i z) + outerTerm Y χ ζ ε S K w x v z := by
  have ht : HasDerivAt (fun t : ℝ => z+t • Y.field z) (Y.field z) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const (Y.field z)).const_add z
  have hz : HasDerivAt (fun t : ℝ => ζ (S⁻¹ • (z+t • Y.field z)))
      (fderiv ℝ ζ (S⁻¹ • z) (S⁻¹ • Y.field z)) 0 :=
    (hζ.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (ht.const_smul S⁻¹) (by simp)
  have hd := hz.smul (integrand_motion Y hk hl hχ he hw hx v z)
  simp only [zero_smul,add_zero,smul_sub,Finset.smul_sum,
    fluxTerm_clip Y hχ hζ he hs hx hr K w v] at hd
  have hf := (clipped_at hK hχ hζ he hx w v S z).differentiableAt one_ne_zero
  have hh := split_deriv (F := fun y t => clipped χ ζ ε S K w y v t)
    (u := Y.motion x) (w := Y.field z) hf hd
  rw [←add_assoc,hh]
  unfold clipped outerTerm
  rw [driveAt_smul,smul_comm (3*Y.scale z)]
  abel

end UniqueCFT.Rigidity.Ward
end
