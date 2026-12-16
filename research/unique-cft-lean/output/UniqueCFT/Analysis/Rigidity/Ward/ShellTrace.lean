module

public import UniqueCFT.Analysis.Rigidity.Ward.Approximation
public import UniqueCFT.Analysis.Rigidity.Ward.RadialRate
public import UniqueCFT.Analysis.Rigidity.Ward.ShellIdentity
public import UniqueCFT.Analysis.Rigidity.Ward.ShellPrincipal
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! A single scalar channel controls both the cutoff increment and
the moving-boundary derivative. The integral may be scalar-valued
in the spin sense even when its integrand is not. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Profile (Config Cutoff)
open Real (log exp)
open MeasureTheory

variable {ι E F V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {χ : Position → ℝ} {R r : ℝ} {f : Position → V}

theorem shell_step (hχ : Cutoff χ R) (hf : ContinuousOn f {z | z ≠ 0}) (hr : 0 < r)
    (n : ℕ) : (r^n)^3 • (∫ z, (χ (r⁻¹ • z) - χ z) • f (r^n • z)) =
      annulus χ f (logRadius r (n+1)) - annulus χ f (logRadius r n) := by
  rw [logRadius_succ,annulus_add hχ hf,add_sub_cancel_left,Real.exp_neg,Real.exp_log hr,
    exp_logRadius hr]
  have he : exp (3*logRadius r n) = (r^n)^3 := by
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.exp_natCast_mul,exp_logRadius hr]
  rw [he,← integral_smul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun z => smul_comm _ _ _)

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq ι]
    {G : Kernel ι E V} {x : Config ι} {v : ι → E} {i : ι}
    {J : ℝ → E →L[ℝ] E} {D S : E →L[ℝ] E}

def Traces (χ : Position → ℝ) (J : ℝ → E →L[ℝ] E) (G : Kernel ι E V)
    (x : Config ι) (v : ι → E) (i : ι) (f : Position → V) : Prop :=
  ∀ s, annulus χ f s = G x (slot (J s) v i)

theorem Traces.step (h : Traces χ J G x v i f) (hχ : Cutoff χ R)
    (hf : ContinuousOn f {z | z ≠ 0}) (hr : 0 < r) (n : ℕ) :
    (r^n)^3 • (∫ z, (χ (r⁻¹ • z) - χ z) • f (r^n • z)) =
      G x (slot (J (logRadius r (n+1))) v i) - G x (slot (J (logRadius r n)) v i) := by
  rw [shell_step hχ hf hr,h,h]

def slotRead [FiniteDimensional ℝ E] (hg : Slots G x) (v : ι → E) (i : ι) : E →L[ℝ] V :=
  LinearMap.toContinuousLinearMap (show E →ₗ[ℝ] V from
    { toFun := fun u => G x (Function.update v i u)
      map_add' := hg.add v i
      map_smul' := hg.smul v i })

theorem Traces.rate [FiniteDimensional ℝ E] [CompleteSpace E] (h : Traces χ J G x v i f)
    (hχ : Cutoff χ R) (hf : ContinuousOn f {z | z ≠ 0}) (hr : 0 < r)
    (hg : Slots G x) (hj : Flux D J S) (n : ℕ) :
    (r^n)^3 • (∫ z, fderiv ℝ χ z (-z) • f (r^n • z)) =
      G x (slot (twist D D S (logRadius r n)) v i) := by
  have he := (radial_rate hχ hf (logRadius r n)).2
  rw [exp_logRadius hr] at he
  refine he.unique ?_
  have hd := (slotRead hg v i).hasFDerivAt.comp_hasDerivAt _ (hj.radial (logRadius r n) (v i))
  exact hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => h s)

variable [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [CompleteSpace V] {P : F →L[ℝ] E} {I : E →L[ℝ] F} {g : Position → E →L[ℝ] F}

theorem traces_projected (hχ : Cutoff χ R) (hg : ContinuousOn g {z | z ≠ 0})
    (hp : ∀ t, I (P (annulus χ (fun z => g z (v i)) t)) = annulus χ (fun z => g z (v i)) t)
    {L : F →L[ℝ] V} (hl : ∀ y, L (I y) = G x (Function.update v i y))
    (he : ∀ z, z ≠ 0 → f z = L (g z (v i))) :
    Traces χ (annulus χ (projected P g)) G x v i f := by
  intro s
  have ha : annulus χ (fun z => g z (v i)) s = I (annulus χ (projected P g) s (v i)) :=
    (hp s).symm.trans (congrArg I (annulus_project P hχ hg s (v i)).symm)
  rw [annulus_congr χ he,← annulus_map hχ (hg.clm_apply continuousOn_const) L,ha,hl]
  rfl

end UniqueCFT.Rigidity.Ward
end
