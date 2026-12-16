module

public import UniqueCFT.Analysis.Rigidity.Ward.Regulated
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Splitting the derivative on the product of the mark space and
the integration variable, and integrating a derivative with fixed
compact support in the latter. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open MeasureTheory Filter Set
open scoped Topology

variable {H V : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : H → Position → V} {x u : H} {z w : Position} {L : V}

theorem split_deriv (hf : DifferentiableAt ℝ (Function.uncurry F) (x,z))
    (hd : HasDerivAt (fun t : ℝ => F (x+t • u) (z+t • w)) L 0) :
    fderiv ℝ (fun y => F y z) x u + fderiv ℝ (F x) z w = L := by
  let D := fderiv ℝ (Function.uncurry F) (x,z)
  have h₁ : HasDerivAt (fun t : ℝ => x+t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have h₂ : HasDerivAt (fun t : ℝ => z+t • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add z
  have h₃ : HasDerivAt (fun t : ℝ => F (x+t • u) (z+t • w)) (D (u,w)) 0 :=
    hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (h₁.prodMk h₂) (by simp)
  have hl : fderiv ℝ (fun y => F y z) x u = D (u,0) := by
    have ha := hf.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk
      (hasFDerivAt_const (𝕜 := ℝ) z x))
    exact congrArg (fun T : H →L[ℝ] V => T u) ha.fderiv
  have hr : fderiv ℝ (F x) z w = D (0,w) := by
    have ha := hf.hasFDerivAt.comp z ((hasFDerivAt_const (𝕜 := ℝ) x z).prodMk
      (hasFDerivAt_id (𝕜 := ℝ) z))
    exact congrArg (fun T : Position →L[ℝ] V => T w) ha.fderiv
  rw [hl,hr,←map_add,Prod.mk_add_mk,add_zero,zero_add]
  exact h₃.unique hd

variable {U : Set H} {T : Set Position} {X : ℝ → H} {t : ℝ}

theorem integral_deriv (ho : IsOpen U) (hx : X t ∈ U) (hd : HasDerivAt X u t)
    (ht : IsCompact T) (hf : ContDiffOn ℝ 1 (Function.uncurry F) (U ×ˢ T))
    (hz : ∀ z ∉ T, ∀ y, F y z = 0) :
    Integrable (fun z => fderiv ℝ (fun y => F y z) (X t) u) ∧
      HasDerivAt (fun s => ∫ z, F (X s) z)
        (∫ z, fderiv ℝ (fun y => F y z) (X t) u) t := by
  have hc := (hf.fderiv_left ho (n := 0)).continuousOn
  let D := fun z => fderiv ℝ (fun y => F y z) (X t)
  have hv : ContinuousOn D T :=
    hc.comp (continuous_const.prodMk continuous_id').continuousOn (fun _ hz => ⟨hx,hz⟩)
  have hm := hv.integrableOn_compact (μ := volume) ht
  have h₀ (z) (hz' : z ∉ T) : D z u = 0 := by
    unfold D
    simp only [hz z hz']
    simp
  have hi : IntegrableOn (fun z => D z u) T :=
    (hv.clm_apply continuousOn_const).integrableOn_compact ht
  refine ⟨hi.integrable_of_forall_notMem_eq_zero h₀,?_⟩
  have h := (hasFDerivAt_integral_of_contDiffOn (μ := volume) (s := T) (ho.mem_nhds hx)
    ht ht.measure_lt_top.ne (Subset.refl _) hf).comp_hasDerivAt t hd
  have he (s) : (∫ z in T, F (X s) z) = ∫ z, F (X s) z :=
    setIntegral_eq_integral_of_forall_compl_eq_zero (fun z h => hz z h _)
  have ht' := ContinuousLinearMap.integral_apply hm u
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero h₀] at ht'
  refine (h.congr_deriv ht').congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  exact (he s).symm

end UniqueCFT.Rigidity.Ward
end
