module

public import UniqueCFT.Analysis.Rigidity.Ward.ShellMap
public import UniqueCFT.Analysis.Rigidity.Ward.Three
import Mathlib.Tactic.Ring

/-! Recover the full shell transformation from its pairing with
every separated scalar mark. The level-three coefficient can have
nonscalar parts before averaging. Only its shell integral is projected
to the scalar sector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (separation)
open MeasureTheory Real

variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {D : E →L[ℝ] E} {K : Kernel (Fin 2) E V} {p : Position}
    {χ : Position → ℝ} {R : ℝ} {g : Position → E →L[ℝ] F}
    {P : F →L[ℝ] E} {I : E →L[ℝ] F} {H : Position → E → F →L[ℝ] V}

def projected (P : F →L[ℝ] E) (g : Position → E →L[ℝ] F) (z : Position) :=
  P.comp (g z)

omit [CompleteSpace E] [CompleteSpace F] in
theorem projected_continuous (P : F →L[ℝ] E) (hg : ContinuousOn g {z | z ≠ 0}) :
    ContinuousOn (projected P g) {z | z ≠ 0} :=
  (ContinuousLinearMap.compL ℝ E F E P).continuous.comp_continuousOn hg

theorem shell_identity (hχ : Profile.Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hk : WardLaw D K) (hs : ∀ y ∈ (separation (Fin 2)).region, Joint K y)
    (hp : p ≠ 0)
    (hn : ∀ x y, (∀ u, K (pairAt p) ![x,u] = K (pairAt p) ![y,u]) → x = y)
    (hi : ∀ q, q ≠ 0 → ∀ v u, H q u (I v) = K (pairAt q) ![v,u])
    (hf : ∀ v t, I (P (annulus χ (fun z => g z v) t)) = annulus χ (fun z => g z v) t)
    (he : ∀ z, z ≠ 0 → ∀ s v u, exp (9*s) • H (exp s • p) u (g (exp s • z) v) =
      H p (flow D s u) (g z (flow D s v)))
    (s t : ℝ) :
    (∫ z, (χ (exp (-t) • z) - χ z) • (exp (3*s) • projected P g (exp s • z))) =
      twist D D (annulus χ (projected P g) t) s := by
  let J := annulus χ (projected P g)
  have hj (v : E) (t : ℝ) : annulus χ (fun z => g z v) t = I (J t v) := by
    exact (hf v t).symm.trans (congrArg I (annulus_project P hχ hg t v).symm)
  have hJ (v : E) : flow D s (J (s+t) v - J s v) = J t (flow D s v) := by
    apply hn
    intro u
    have hn' := smul_ne_zero (exp_pos s).ne' hp
    have hb := annulus_paired hχ (hg.clm_apply (continuousOn_const (c := v)))
      (hg.clm_apply (continuousOn_const (c := flow D s v)))
      (H (exp s • p) (flow D (-s) u)) (H p (flow D s (flow D (-s) u)))
      (s := s) (fun z hz => he z hz s v (flow D (-s) u)) t
    rw [hj,hj,hj,← map_sub,hi _ hn',hi _ hp,pair_dilation hk hs hp,smul_smul,← exp_add,
      show 6*s + -6*s = 0 by ring,exp_zero,one_smul,flow_cancel'] at hb
    exact hb
  have ha := annulus_add hχ (projected_continuous P hg) s t
  rw [← sub_eq_iff_eq_add'] at ha
  rw [← ha]
  ext v
  rw [sub_apply,twist_apply]
  exact (flow_cancel D s (J (s+t) v - J s v)).symm.trans
    (congrArg (flow D (-s)) (hJ v))

end UniqueCFT.Rigidity.Ward
end
