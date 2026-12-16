module

public import UniqueCFT.Model.Report.Profile.OuterEval
public import UniqueCFT.Model.Report.Null.FarSeries
import Mathlib.Data.Fintype.BigOperators

/-! The normalized multilinear table agrees exactly with the
single inserted level in the discrete exterior expansion. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift Filter Null
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level)
open Rigidity.Profile
open Arc (Mark Position meanToMark markToMean)
open Arc.Far
open scoped Classical TensorProduct Topology

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {n : ℕ} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    {hμ : IsSubsequentialScalingLimit ν p mesh μ} {hcf : IsConformalField μ Δ}
    {h : Fixed P D.slot μ n D.positive Δ K}
    {hs : Sound D μ Δ good} {hk : Eligible P D.slot μ K}
    {hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K}
    {hL : Local K R} {hr : R < 1/2} {hn : 1 < n}
    {B : Base A} {q : A ⊗[ℝ] Space P.menu.A} {ψ : P.menu.A → P.menu.A}
    {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    {T : Arc.Reading B n P.menu.A}
    {τ : Type*} [Fintype τ]

set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (v : τ → Frame A hμ hcf 3)

def inverseMark (e : ℝ) : Module.End ℝ (Mark A ↥(level hcf.1 e)) :=
  (Frame.coord A hμ hcf e).toLinearMap.comp
    ((Frame.transfer G e).symm.toContinuousLinearMap.toLinearMap.comp
      (Frame.coord A hμ hcf e).symm.toLinearMap)

theorem inverseMark_pow (e : ℝ) (x : Frame A hμ hcf e) (k : ℕ) :
    (inverseMark G e ^ k) (Frame.coord A hμ hcf e x) =
      Frame.coord A hμ hcf e (((Frame.transfer G e).symm.toContinuousLinearMap^k) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,pow_succ',mul_apply_eq_comp]
    simp only [inverseMark,LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply,
      ContinuousLinearMap.coe_coe]

def outerLegs :=
  outer_reading hμ hcf h hs hk hf hL hr hn G.system G.marker (inverseMark G 3)
    (fun i => Frame.coord A hμ hcf 3 (v i))

theorem outerLegs_apply (k : ℕ) (y : Grid (τ × Fin 3)) :
    outerLegs G v k y = bundle (fun i => shiftA A P.menu.A (placeGrid y i)
      (Frame.input G 3 (((Frame.transfer G 3).symm.toContinuousLinearMap^k) (v i)))) := by
  unfold outerLegs outer_reading
  simp only [inverseMark_pow,Frame.input_apply]

private theorem cancel_power {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (C : E ≃L[ℝ] E) (x : E) (k : ℕ) :
    (C.symm.toContinuousLinearMap^k) ((C.toContinuousLinearMap^k) x) = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,mul_apply_eq_comp,pow_succ',mul_apply_eq_comp]
    change (C.symm.toContinuousLinearMap^k) (C.symm (C _)) = _
    rw [C.symm_apply_apply,ih]

theorem outerSample (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (V : Arc.Local A P.menu.A) (e : ℝ) (k : ℕ) (y : Grid (τ × Fin 3)) (z : Site) :
    far_sample (outerLegs G v) ℓ l ((G.marker e).M ((G.marker e).L V)) k y z =
      outerEval G v V e k
        (normalized (realCoupling G (outerLevel e)) (realTable G ℓ l (outerLevel e)) k
          (extendGrid y z)) := by
  rw [outerEval_apply,real_normalized,far_sample,outerLegs_apply]
  apply congrArg l
  apply congrArg ℓ
  apply Null.eval_ext
  intro x
  rw [Arc.eval_prod,eval_bundle,eval_bundle,Fintype.prod_option,mul_comm]
  refine congrArg₂ (· * ·) ?_ rfl
  change Null.eval x (shiftA A P.menu.A z ((G.marker e).M ((G.marker e).L V))) =
    Null.eval x (shiftA A P.menu.A z (Frame.input G e
      (((Frame.transfer G e).symm.toContinuousLinearMap^k)
        (((Frame.transfer G e).toContinuousLinearMap^k) (Frame.output G e V)))))
  rw [cancel_power,Frame.input_apply,Frame.output_apply,LinearEquiv.apply_symm_apply]

end UniqueCFT.Report.Profile
end
