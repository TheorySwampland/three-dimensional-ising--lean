module

public import UniqueCFT.Conformal.Domain.PlaneBoundaryKernel

/-! A one-sided exponential in total physical energy is heat evolution
of any joint test. We smear actual time translates and use Fourier
inversion on the positive axis, so no common choice of negative-energy
continuation is imposed on the two sides. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter OSReconstruction FourierTransform
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped Topology InnerProductSpace FourierTransform Real

variable {m : ℕ} {E : Euclidean 2} {R : WightmanFamily 2}

theorem physics_shift (t : ℝ) (ψ : Test 2 m) (ξ : Config 2 m) :
    physics (timeShiftSchwartzNPoint (d := 2) t ψ) ξ =
      realPhase t (totalTail ξ) * physics ψ ξ := by
  rw [physics_apply, flatten_timeShift, section43_physicsFourierFlatCLM_translateSchwartz_apply,
    physics_apply, realPhase]
  apply congrArg (· * _)
  apply congrArg Complex.exp
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Pi.smul_apply, smul_eq_mul, flatTimeShiftDirection, Equiv.symm_apply_apply,
    flattenCLEquivReal_apply]
  simp [Fin.sum_univ_succ, totalTail, ← Finset.mul_sum]
  ring

def physicsEval (ξ : Config 2 m) : Test 2 m →L[ℂ] ℂ :=
  ((BoundedContinuousFunction.evalCLM ℂ ξ).comp
    (SchwartzMap.toBoundedContinuousFunctionCLM ℂ (Config 2 m) ℂ)).comp physics

theorem physicsEval_apply (ξ : Config 2 m) (ψ : Test 2 m) : physicsEval ξ ψ = physics ψ ξ := rfl

theorem packet_inverse (f : TestLine) (p : ℝ) :
    (∫ t : ℝ, 𝓕 f t * realPhase t p) = f (p / (2*π)) := by
  conv_rhs => rw [← fourierInv_fourier_eq (F := TestLine) f,
    SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  refine integral_congr_ae (.of_forall fun t => ?_)
  dsimp only
  rw [Real.inner_apply, smul_eq_mul, realPhase, mul_comm]
  congr 2
  push_cast
  field_simp

theorem heat_packet_apply {t : ℝ} (ht : 0 < t) {p : ℝ} (hp : 0 ≤ p) :
    section43PsiZTimeTest t ht (p / (2*π)) = damping t p := by
  rw [time_test_phase ht (by positivity), phase, frequency, Diamond.Domain.vertical, damping]
  apply congrArg Complex.exp
  rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
  ring_nf
  simp [Complex.I_sq]

theorem Pair.joint_heat (h : Pair E R) {t : ℝ} (ht : 0 < t) {φ ψ : Test 2 m}
    (he : ∀ ξ, PositiveMomenta ξ → physics φ ξ = damping t (totalTail ξ) * physics ψ ξ) :
    h.joint m φ = (timeHeat R).T t (h.joint m ψ) := by
  let f := section43PsiZTimeTest t ht
  let a : Config 2 m := fun _ => Diamond.time
  obtain ⟨w,hw⟩ := exists_smear a (𝓕 f) ψ
  have hs (r : ℝ) : SchwartzMap.compSubConstCLM ℂ (r • a) ψ =
      timeShiftSchwartzNPoint (d := 2) r ψ := by
    apply SchwartzMap.ext
    intro x
    rw [SchwartzMap.compSubConstCLM_apply, timeShiftSchwartzNPoint_apply,
      ← physical_time_vec]
    rfl
  simp_rw [hs] at hw
  have hφ : h.joint m φ = h.joint m w := by
    refine h.joint_congr fun ξ hξ => ?_
    rw [he _ hξ, ← physicsEval_apply ξ w, hw]
    simp_rw [physicsEval_apply, physics_shift, ← mul_assoc]
    rw [integral_mul_const, packet_inverse, heat_packet_apply ht hξ.total]
  rw [hφ, timeHeat_packet R ht]
  apply ext_inner_left ℂ
  intro x
  rw [inner_packet]
  refine (hw ((innerSL ℂ x).comp (h.joint m))).trans ?_
  refine integral_congr_ae (.of_forall fun r => ?_)
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [timeGroup_apply, physical_time_vec, h.translation_time]
  rfl

end UniqueCFT.GNS.Spectrum.Wick
end
