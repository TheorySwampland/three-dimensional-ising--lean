module

public import UniqueCFT.Conformal.Domain.PlaneMatrix
public import UniqueCFT.Conformal.Domain.PlaneTruncate
public import UniqueCFT.Conformal.Spectrum.Projection

/-! Conditional separation with an unbounded plane insertion. We first
move a bounded reading through the projection and then approximate in
the multiplication graph. Only the product of the two outer readings,
not either of their squares times the central reading, must be in L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set Entropy.Planar Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Diamond.Domain.Magnetic.Plane (truncate truncate_error truncate_eventually projection_conditional)
open Diamond.Domain.Magnetic.Plane renaming record → truncation
open scoped InnerProductSpace ComplexConjugate Topology

attribute [local instance] plane_le

variable {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} {n m : ℕ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (D : Plane μ)

theorem Plane.bounded_record (u : OrderedTest n) (v : OrderedTest m)
    {q : Lp ℝ 2 μ.toMeasure} (hq : AEStronglyMeasurable[globalGerm] q μ.toMeasure)
    (k : ℕ) :
    (∫ ω, conj (u.eval (D.θ ω)) * ((truncate k (q ω) : ℂ) * v.eval ω) ∂μ.toMeasure)
      = ⟪record hμ ⟨n,u⟩,(truncation hq k).op (record hμ ⟨m,v⟩)⟫_ℂ := by
  let _ : Fact (localField positiveTime ≤ (inferInstance : MeasurableSpace TemperedField)) :=
    ⟨localField_le positiveTime⟩
  have hp : AEStronglyMeasurable[localField positiveTime] q μ.toMeasure :=
    mem_lpMeas_iff_aestronglyMeasurable.mp
      (plane_below hμ (mem_lpMeas_iff_aestronglyMeasurable.mpr hq))
  let x : Space (localField positiveTime) μ.toMeasure := ⟨v.vector hμ, v.vector_mem hμ⟩
  let y := (truncation hp k).op x
  have hy : y.val =ᵐ[μ.toMeasure] fun ω => (truncate k (q ω) : ℂ) * v.eval ω :=
    ((truncation hp k).op_ae x).trans
      ((EventuallyEq.rfl (f := fun ω => (truncate k (q ω) : ℂ))).mul (v.vector_ae hμ))
  have he : (plane μ).orthogonalProjectionOnto y.val =
      (truncation hq k).op (record hμ ⟨m,v⟩) := by
    apply eq_of_ae
    have hi := (Lp.memLp y.val).integrable (by norm_num)
    refine (projection_conditional y.val).trans
      ((condExp_congr_ae ((truncation hp k).op_smul x)).trans ?_)
    refine (condExp_smul_of_aestronglyMeasurable_left (truncation hq k).measurable
      (hi.congr ((truncation hp k).op_smul x))
      ((Lp.memLp x.val).integrable (by norm_num))).trans ?_
    exact ((EventuallyEq.rfl (f := fun ω => truncate k (q ω))).smul
      (projection_conditional (m := globalGerm) x.val).symm).trans
        ((truncation hq k).op_smul _).symm
  rw [← he]
  exact D.separation.reflected_integral D.preserve D.fixed D.reverse
    (u.vector_mem hμ) y.property (u.vector_ae hμ) hy

theorem truncated_pair_limit {q : Lp ℝ 2 μ.toMeasure} {Y : TemperedField → ℝ}
    (hY : MemLp Y 2 μ.toMeasure) :
    Tendsto (fun k => ∫ ω, truncate k (q ω) * Y ω ∂μ.toMeasure)
      atTop (𝓝 (∫ ω, q ω * Y ω ∂μ.toMeasure)) := by
  refine tendsto_integral_of_dominated_convergence
    (fun ω => ‖q ω * Y ω‖ + ‖q ω * Y ω‖) (fun k => ?_) ?_ (fun k => ?_) ?_
  · exact ((show Continuous (truncate k) by unfold truncate; fun_prop)
      |>.comp_aestronglyMeasurable (Lp.memLp q).aestronglyMeasurable).mul hY.aestronglyMeasurable
  · have hi := ((Lp.memLp q).integrable_mul hY).norm
    exact hi.add hi
  · refine .of_forall fun ω => ?_
    have ht := truncate_error k (q ω)
    have hk := abs_sub_abs_le_abs_sub (truncate k (q ω)) (q ω)
    rw [norm_mul, norm_mul, ← add_mul]
    simp only [Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  · refine .of_forall fun ω => tendsto_const_nhds.congr' ?_
    filter_upwards [truncate_eventually (q ω)] with k hk
    rw [hk]

end UniqueCFT.GNS.Spectrum.Wick
end
