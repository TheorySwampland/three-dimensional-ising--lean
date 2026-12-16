module

public import UniqueCFT.Model.Report.Profile.OuterFrame
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Evaluation
public import UniqueCFT.Analysis.Rigidity.Ward.Recurrence
import Mathlib.Tactic.Ring

/-! Evaluation on the moving inserted state. The other marks are
fixed. The volume times the evaluation is a generalized eigenvector
of forward shift, with exponent three minus the inserted energy. -/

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

abbrev OuterTable (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (τ : Type*) (e : ℝ) :=
  ContinuousMultilinearMap ℝ (fun i : Option τ => Frame A hμ hcf (outerLevel e i)) ℝ

def outerArgs (v : τ → Frame A hμ hcf 3) {e : ℝ} (w : Frame A hμ hcf e) :
    ∀ i : Option τ, Frame A hμ hcf (outerLevel e i)
  | none => w
  | some i => v i

def outerSlot (v : τ → Frame A hμ hcf 3) (e : ℝ) :
    Frame A hμ hcf e →L[ℝ] OuterTable A hμ hcf τ e →L[ℝ] ℝ :=
  (Short.atSlot (Z := ℝ) (outerArgs v (e := e) 0) none).flip

theorem outerSlot_apply (v : τ → Frame A hμ hcf 3) (e : ℝ) (w : Frame A hμ hcf e)
    (t : OuterTable A hμ hcf τ e) : outerSlot v e w t = t (outerArgs v w) := by
  change t (Function.update (outerArgs v (e := e) 0) none w) = _
  congr 1
  funext i
  cases i with
  | none =>
    exact Function.update_self (β := fun i : Option τ => Frame A hμ hcf (outerLevel e i))
      none w (outerArgs v (e := e) 0)
  | some i =>
    exact Function.update_of_ne (β := fun j : Option τ => Frame A hμ hcf (outerLevel e j))
      (Option.some_ne_none i) w (outerArgs v (e := e) 0)

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)
    (v : τ → Frame A hμ hcf 3) (V : Arc.Local A P.menu.A)

def outerEval (e : ℝ) (k : ℕ) : OuterTable A hμ hcf τ e →L[ℝ] ℝ :=
  outerSlot v e (((Frame.transfer G e).toContinuousLinearMap^k) (Frame.output G e V))

theorem outerEval_apply (e : ℝ) (k : ℕ) (t : OuterTable A hμ hcf τ e) :
    outerEval G v V e k t =
      t (outerArgs v (((Frame.transfer G e).toContinuousLinearMap^k) (Frame.output G e V))) :=
  outerSlot_apply _ _ _ _

private theorem order_of_power {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : ℝ} {m : ℕ}
    {C : E →L[ℝ] E} (x : E) (L : E →L[ℝ] W →L[ℝ] ℝ) (hn : 2 ≤ n)
    (hh : (C - Real.exp (-Real.log n*e) • 1)^m = 0) :
    Rigidity.Ward.Order (Real.exp ((3-e)*Real.log n)) m
      (fun k => ((n:ℝ)^k)^3 • L ((C^k) x)) := by
  have hu : Rigidity.Ward.Order (Real.exp (-Real.log n*e)) m (fun k : ℕ => (C^k) x) := by
    refine Rigidity.Ward.Order.recurrence hh (fun k => ?_)
    rw [pow_succ',mul_apply_eq_comp]
  have hr : Real.exp ((3-e)*Real.log n) = (n:ℝ)^3 * Real.exp (-Real.log n*e) := by
    rw [show (3-e)*Real.log n = ↑(3:ℕ)*Real.log n + -Real.log n*e by push_cast; ring,
      Real.exp_add,Real.exp_natCast_mul,Real.exp_log (base_pos hn)]
  have hp (k : ℕ) : ((n:ℝ)^k)^3 = ((n:ℝ)^3)^k := by rw [←pow_mul,←pow_mul,Nat.mul_comm]
  simp_rw [hr,hp]
  exact (hu.map L).weight ((n:ℝ)^3)

theorem outerEval_order (e : ℝ) :
    Rigidity.Ward.Order (Real.exp ((3-e)*Real.log n)) B.order
      (fun k => ((n:ℝ)^k)^3 • outerEval G v V e k) :=
  order_of_power (E := Frame A hμ hcf e) (W := OuterTable A hμ hcf τ e)
    (C := (Frame.transfer G e).toContinuousLinearMap) (n := n) (m := B.order) (e := e)
    (Frame.output G e V) (outerSlot v e) hn (Frame.nilpotent G e)

end UniqueCFT.Report.Profile
end
