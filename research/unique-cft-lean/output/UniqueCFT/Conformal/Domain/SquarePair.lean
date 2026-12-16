module

public import UniqueCFT.Conformal.Domain.PlaneBound
public import UniqueCFT.Field.Coupling.Dense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The separated square estimate is closed in each local L² variable.
Thus bounded continuous cylinder functions suffice even when the
product of the two limiting variables is not yet known to lie in L². -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open MeasureTheory Filter Set QFTInfra.Foundation QFTModel.Ising3D
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : ℝ}

/-- The extended integral avoids presupposing integrability of the
product. -/
def Square (C : ℝ) (f g : Lp ℝ 2 μ) : Prop :=
  (∫⁻ ω, ENNReal.ofReal (f ω ^ 2 * g ω ^ 2) ∂μ) ≤
    ENNReal.ofReal (C * ‖f‖ ^ 2 * ‖g‖ ^ 2)

variable {f g : Lp ℝ 2 μ}

theorem Square.swap (h : Square C f g) : Square C g f := by
  unfold Square at *
  simp_rw [mul_comm (g _ ^ 2)]
  rwa [mul_right_comm C]

theorem square_closed (C : ℝ) (g : Lp ℝ 2 μ) : IsClosed {f | Square C f g} := by
  apply IsSeqClosed.isClosed
  intro v u hv hu
  obtain ⟨s, hs, he⟩ := (tendstoInMeasure_of_tendsto_Lp hu).exists_seq_tendsto_ae
  let F := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (v (s n) ω ^ 2 * g ω ^ 2)
  have hm (n : ℕ) : Measurable (F n) :=
    (((Lp.stronglyMeasurable _).measurable.pow_const 2).mul
      ((Lp.stronglyMeasurable _).measurable.pow_const 2)).ennreal_ofReal
  have ht := (((hu.norm.comp hs.tendsto_atTop).pow 2).const_mul C).mul_const (‖g‖ ^ 2)
  apply le_trans _ ((lintegral_liminf_le (μ := μ) (u := atTop) hm).trans
    (le_trans (liminf_le_liminf (Eventually.of_forall fun n => (show Square C (v (s n)) g from
      hv (s n)))) (ENNReal.tendsto_ofReal ht).liminf_eq.le))
  apply lintegral_mono_ae
  filter_upwards [he] with ω hω
  exact (ENNReal.tendsto_ofReal ((hω.pow 2).mul_const (g ω ^ 2))).liminf_eq.ge

theorem square_of_cylinders {U V : Set (Point 2)} {ν : FieldLaw}
    (h : ∀ f ∈ Coupling.Cylinder.functions U ν.toMeasure,
      ∀ g ∈ Coupling.Cylinder.functions V ν.toMeasure, Square C f g)
    {f g : Lp ℝ 2 ν.toMeasure} (hf : f ∈ lpMeas ℝ ℝ (Coupling.localField U) 2 ν.toMeasure)
    (hg : g ∈ lpMeas ℝ ℝ (Coupling.localField V) 2 ν.toMeasure) : Square C f g := by
  have hx : f ∈ closure (Coupling.Cylinder.functions U ν.toMeasure : Set (Lp ℝ 2 ν.toMeasure)) :=
    Coupling.Cylinder.total _ _ hf
  have hy : g ∈ closure (Coupling.Cylinder.functions V ν.toMeasure : Set (Lp ℝ 2 ν.toMeasure)) :=
    Coupling.Cylinder.total _ _ hg
  refine closure_minimal ?_ (square_closed C g) hx
  intro v hv
  exact Square.swap (closure_minimal
    (fun u hu => (h v hv u hu).swap) (square_closed C v) hy)

theorem Square.jointBound {y : Lp ℂ 2 μ} (hC : 0 ≤ C) (h : Square C f g)
    (hg : g =ᵐ[μ] fun ω => ‖y ω‖) : JointBound f y (Real.sqrt C * ‖f‖ * ‖y‖) := by
  let u (ω : Ω) := f ω • y ω
  have hu : (fun ω => ‖u ω‖ ^ 2) =ᵐ[μ] (fun ω => f ω ^ 2 * g ω ^ 2) := by
    filter_upwards [hg] with ω hω
    simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hω]
  have hn : ‖g‖ = ‖y‖ := Lp.norm_eq_norm_of_ae_eq
    (hg.mono fun _ hω => by rw [hω, norm_norm])
  have hh : (∫⁻ ω, ENNReal.ofReal (‖u ω‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal ((Real.sqrt C * ‖f‖ * ‖y‖)^2) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC, ← hn]
    refine le_trans (lintegral_congr_ae ?_).le h
    exact hu.mono fun ω hω => congrArg ENNReal.ofReal hω
  have hm : AEStronglyMeasurable u μ :=
    ((Lp.stronglyMeasurable f).smul (Lp.stronglyMeasurable y)).aestronglyMeasurable
  have hp : 0 ≤ᵐ[μ] (fun ω => ‖u ω‖ ^ 2) := Eventually.of_forall fun _ => sq_nonneg _
  have hi : Integrable (fun ω => ‖u ω‖ ^ 2) μ :=
    ⟨(hm.aemeasurable.norm.pow_const _).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  have hr := (memLp_two_iff_integrable_sq_norm hm).mpr hi
  refine ⟨hr.toLp u, hr.coeFn_toLp, ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_sq]
  refine le_trans (le_of_eq (integral_congr_ae (g := fun ω => ‖u ω‖ ^ 2) ?_)) ?_
  · exact hr.coeFn_toLp.mono fun ω hω => congrArg (fun v => ‖v‖^2) hω
  exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
    ((ofReal_integral_eq_lintegral_ofReal hi hp).le.trans hh)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
