module

public import StressTensor.IsingIII.RealTime.Band.Commute
public import UniqueCFT.Conformal.Domain.Conjugate
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! Strong time averages of bounded operators. The integral acts on each
vector separately. Its translated orbit is a convolution in which all
differentiation falls on the compact scalar test. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Average

open Filter MeasureTheory UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain
open scoped InnerProductSpace Topology ContDiff Convolution ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (U : OneParameterUnitaryGroup E) (B : E →L[ℂ] E)
    {f : ℝ → ℝ} {x y : E}

/-- The operator at negative physical time, as required by the point-form pairing. -/
def family : OperatorFamily E where
  op t := (U.U (-t)).comp (B.comp (U.U t))
  continuous x := (orbit_joint U).comp
    ((continuous_id.neg).prodMk (B.continuous.comp (U.continuous x)))
  bound := ‖B‖
  estimate t x := by
    simp only [ContinuousLinearMap.comp_apply, norm_orbit]
    exact (B.le_opNorm _).trans_eq (by rw [norm_orbit])

theorem integrable (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    Integrable (fun t => f t • U.U (-t) (B (U.U t x))) :=
  (family U B).integrable hf hc x

def op (hf : Continuous f) (hc : HasCompactSupport f) : E →L[ℂ] E :=
  (family U B).average hf hc

theorem op_apply (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    op U B hf hc x = ∫ t, f t • U.U (-t) (B (U.U t x)) := rfl

theorem estimate (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    ‖op U B hf hc x‖ ≤ (∫ t, |f t|) * ‖B‖ * ‖x‖ := by
  rw [op_apply, mul_assoc, ← integral_mul_const]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (integrable U B hf hc x).norm
      ((hf.integrable_of_hasCompactSupport hc).abs.mul_const _) ?_)
  intro t
  change ‖f t • U.U (-t) (B (U.U t x))‖ ≤ |f t| * (‖B‖ * ‖x‖)
  rw [norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left ((family U B).estimate t x) (abs_nonneg _)

theorem bound (hf : Continuous f) (hc : HasCompactSupport f) :
    ‖op U B hf hc‖ ≤ (∫ t, |f t|) * ‖B‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
    (integral_nonneg fun _ => abs_nonneg _) (norm_nonneg _)) (estimate U B hf hc)

theorem matrix (hf : Continuous f) (hc : HasCompactSupport f) (x y : E) :
    ⟪x, op U B hf hc y⟫_ℂ =
      ∫ t, (f t : ℂ) * ⟪U.U t x, B (U.U t y)⟫_ℂ := by
  rw [op_apply, ← integral_inner (integrable U B hf hc y)]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [← Complex.coe_smul, inner_smul_right, Band.time_inner, neg_neg]

theorem adjoint (hf : Continuous f) (hc : HasCompactSupport f) :
    (op U B hf hc).adjoint = op U B.adjoint hf hc := by
  apply ContinuousLinearMap.ext
  intro y
  refine ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm,
    matrix, matrix, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [map_mul, Complex.conj_ofReal, inner_conj_symm, ContinuousLinearMap.adjoint_inner_right]

theorem selfAdjoint (hB : IsSelfAdjoint B) (hf : Continuous f) (hc : HasCompactSupport f) :
    IsSelfAdjoint (op U B hf hc) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint,
    ← ContinuousLinearMap.star_eq_adjoint, hB.star_eq]

theorem mem_commutant (hf : Continuous f) (hc : HasCompactSupport f)
    {M : VonNeumannAlgebra E}
    (h : ∀ t ∈ tsupport f, (U.U (-t)).comp (B.comp (U.U t)) ∈ M.commutant) :
    op U B hf hc ∈ M.commutant :=
  (family U B).average_mem_commutant hf hc h

theorem mem (hf : Continuous f) (hc : HasCompactSupport f) {M : VonNeumannAlgebra E}
    (h : ∀ t ∈ tsupport f, (U.U (-t)).comp (B.comp (U.U t)) ∈ M) :
    op U B hf hc ∈ M := by
  rw [← M.commutant_commutant]
  apply mem_commutant
  rwa [VonNeumannAlgebra.commutant_commutant]

/-- The positive conjugation orbit for a fixed input vector. -/
def orbit (x : E) (r : ℝ) : E := U.U r (B (U.U (-r) x))

theorem orbit_continuous (x : E) : Continuous (orbit U B x) :=
  (orbit_joint U).comp (continuous_id.prodMk
    (B.continuous.comp ((U.continuous x).comp continuous_id.neg)))

theorem orbit_zero (x : E) : orbit U B x 0 = B x := by
  rw [orbit, neg_zero, U.zero, one_apply_eq_self, one_apply_eq_self]

theorem convolution (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    orbit U (op U B hf hc) x =
      (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] orbit U B x) := by
  funext r
  rw [orbit, op_apply, ← (U.U r).integral_comp_comm (integrable U B hf hc _),
    convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  have group (a b : ℝ) (z : E) : U.U a (U.U b z) = U.U (a+b) z := by
    rw [U.add, ContinuousLinearMap.comp_apply]
  dsimp only
  rw [ContinuousLinearMap.map_smul_of_tower, ContinuousLinearMap.lsmul_apply, orbit,
    group, group, neg_sub, sub_eq_add_neg, sub_eq_add_neg]

theorem at_zero (hf : Continuous f) (hc : HasCompactSupport f) (x : E) :
    op U B hf hc x = (f ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] orbit U B x) 0 := by
  rw [← convolution U B hf hc, orbit_zero]

/-- The sign in the translated test is positive because the original
integrand uses the negative conjugation orbit. -/
theorem translate (hf : Continuous f) (hc : HasCompactSupport f) (r : ℝ) (x : E) :
    U.U r (op U B hf hc (U.U (-r) x)) =
      op U B (f := fun s => f (s+r)) (hf.comp (continuous_id.add continuous_const))
        (hc.comp_homeomorph (Homeomorph.addRight r)) x := by
  change orbit U (op U B hf hc) x r = _
  rw [convolution, convolution_def, ← integral_add_right_eq_self
    (fun t => (ContinuousLinearMap.lsmul ℝ ℝ (f t)) (orbit U B x (r-t))) r]
  simp only [ContinuousLinearMap.lsmul_apply, orbit, op_apply, add_comm _ r,
    sub_add_eq_sub_sub, sub_self, zero_sub, neg_neg]

end StressTensor.IsingIII.RealTime.Average
end
