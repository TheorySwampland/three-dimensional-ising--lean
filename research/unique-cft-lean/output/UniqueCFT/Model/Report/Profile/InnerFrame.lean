module

public import UniqueCFT.Model.Report.Profile.OuterFrame
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Evaluation
public import UniqueCFT.Analysis.Rigidity.Profile.Short.Slots
public import UniqueCFT.Lattice.Report.Arc.Far.BundleDerivative

/-! A free argument of a normalized many-point reading. The same index
set and the same grid are retained when one level is replaced. -/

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

omit [FiniteDimensional ℝ A] in
private theorem omit_ext {Y : Type} (i : τ) {f g : τ → Arc.Local A Y}
    (he : ∀ j, j ≠ i → f j = g j) : omitAt f i = omitAt g i := by
  unfold omitAt
  exact congrArg bundle (funext fun j => he j.val j.property)

variable [DecidableEq τ]

def innerLevel (i : τ) (e : ℝ) (j : τ) := if j = i then e else 3

abbrev InnerTable (A : Type) [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (i : τ) (e : ℝ) :=
  ContinuousMultilinearMap ℝ (fun j : τ => Frame A hμ hcf (innerLevel i e j)) ℝ

def frameCast {d e : ℝ} (he : d = e) :
    Frame A hμ hcf d →L[ℝ] Frame A hμ hcf e := by
  cases he
  exact ContinuousLinearMap.id _ _

def innerArgs (v : τ → Frame A hμ hcf 3) (i : τ) (e : ℝ) :
    ∀ j, Frame A hμ hcf (innerLevel i e j) :=
  fun j => if hj : j = i then 0 else frameCast (show 3 = innerLevel i e j by
    simp [innerLevel,hj]) (v j)

def innerEval (v : τ → Frame A hμ hcf 3) (i : τ) (e : ℝ) :
    InnerTable A hμ hcf i e →L[ℝ] Frame A hμ hcf e →L[ℝ] ℝ :=
  ((Short.atSlot (Z := ℝ) (innerArgs v i e) i).flip.comp
    (frameCast (show e = innerLevel i e i by simp [innerLevel]))).flip

theorem innerEval_apply (v : τ → Frame A hμ hcf 3) (i : τ) (e : ℝ)
    (t : InnerTable A hμ hcf i e) (w : Frame A hμ hcf e) :
    innerEval v i e t w = t (Function.update (innerArgs v i e) i
      (frameCast (show e = innerLevel i e i by simp [innerLevel]) w)) := rfl

variable (G : LevelFamily hμ hcf h hs hk hf hL hr hn B q T)

private theorem input_cast {e d : ℝ} (he : d = e) (k : ℕ) (v : Frame A hμ hcf d) :
    Frame.input G e (((Frame.transfer G e).symm.toContinuousLinearMap^k) (frameCast he v)) =
      Frame.input G d (((Frame.transfer G d).symm.toContinuousLinearMap^k) v) := by
  subst e
  rfl

theorem inner_normalized (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (v : τ → Frame A hμ hcf 3) (i : τ) (e : ℝ) (k : ℕ) (y : Grid (τ × Fin 3))
    (u : Arc.Local A P.menu.A) :
    innerEval v i e
      (normalized (realCoupling G (innerLevel i e)) (realTable G ℓ l (innerLevel i e)) k y)
      (((Frame.transfer G e).toContinuousLinearMap^k) (Frame.output G e u)) =
      l (ℓ (Arc.prod A P.menu.A
        (shiftA A P.menu.A (placeGrid y i) ((G.marker e).M ((G.marker e).L u)))
        (omitAt (fun j => shiftA A P.menu.A (placeGrid y j)
          (Frame.input G 3 (((Frame.transfer G 3).symm.toContinuousLinearMap^k) (v j)))) i))) := by
  rw [innerEval_apply,real_normalized]
  apply congrArg l
  apply congrArg ℓ
  rw [← bundle_slot _ i]
  refine congrArg₂ (fun x y => Arc.prod A P.menu.A x y) ?_ ?_
  · rw [Function.update_self,input_cast]
    have he := Short.back_cancel (Frame.transfer G e) k (Frame.output G e u)
    unfold Short.back at he
    rw [he,Frame.input_apply,Frame.output_apply,LinearEquiv.apply_symm_apply]
  · refine omit_ext i fun j hj => ?_
    simp only [Function.update_of_ne hj,innerArgs,dite_eq_right hj,input_cast]

end UniqueCFT.Report.Profile
end
