module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryKernel
public import UniqueCFT.Conformal.Domain.PlaneBoundaryLaplaceSlice

/-! The physics Fourier transform of the test obtained by prepending
one real spacetime test. Only that test has to be compactly supported. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open OSReconstruction MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

variable {m : ℕ}

private def realWave (ξ x : Config 2 m) : ℂ := Complex.exp (Complex.I *
    ∑ i, ∑ j, (x i j : ℂ) * (ξ i j : ℂ))

private theorem physics_integral (ψ : Test 2 m) (ξ : Config 2 m) :
    physics ψ ξ = ∫ x : Config 2 m, realWave ξ x * ψ x := by
  rw [physics_apply, ← physicsFourierFlatCLM_integral, integral_flatten_change_of_variables m 3]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  have hv : OSReconstruction.flattenSchwartzNPoint (d := 2) ψ (flattenCLEquivReal m 3 x) = ψ x := by
    rw [OSReconstruction.flattenSchwartzNPoint_apply]
    exact congrArg ψ ((flattenCLEquivReal m 3).symm_apply_apply x)
  simp only [hv]
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [flattenCLEquivReal_apply, Equiv.symm_apply_apply, realWave]

private theorem physics_cons (f : RealTest) (ψ : Test 2 m) (φ : Test 2 (m+1))
    (he : ∀ x, φ x = (f (x 0) : ℂ) * ψ (Fin.tail x)) (ξ : Config 2 (m+1)) :
    physics φ ξ =
      (∫ x : Point 2, realPhase (x 0) (ξ 0 0) *
        Complex.exp (Complex.I * ∑ i : Fin 2, (x i.succ : ℂ) * (ξ 0 i.succ : ℂ)) *
        (f x : ℂ)) * physics ψ (Fin.tail ξ) := by
  have hm := (volume_preserving_piFinSuccAbove (n := m) (fun _ => Point 2) 0).symm
  rw [physics_integral, physics_integral, ← hm.integral_comp', ← integral_prod_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun x => ?_
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq, he, Fin.cons_zero, Fin.tail_cons, realWave]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (n := 2)]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail, realPhase, mul_add, Complex.exp_add]
  rw [mul_assoc Complex.I]
  ring

theorem physics_prepend (f : RealTest) (hf : HasCompactSupport (f : Point 2 → ℝ))
    (ψ : Test 2 m) (φ : Test 2 (m+1)) (he : ∀ x, φ x = (f (x 0) : ℂ) * ψ (Fin.tail x))
    (ξ : Config 2 (m+1)) :
    physics φ ξ = ∫ t : ℝ, realPhase t (ξ 0 0) * spatial f t (Fin.tail (ξ 0)) *
      physics ψ (Fin.tail ξ) := by
  rw [physics_cons f ψ φ he, integral_mul_const]
  exact congrArg (· * physics ψ (Fin.tail ξ))
    (phase_slices f hf (Fin.tail (ξ 0)) (fun t => realPhase t (ξ 0 0)) (by unfold realPhase; fun_prop))

end UniqueCFT.GNS.Spectrum.Wick
end
