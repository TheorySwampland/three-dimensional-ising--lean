module

public import UniqueCFT.Model.Report.Profile.Levels
public import UniqueCFT.Lattice.Report.Arc.Susceptibility
public import UniqueCFT.Lattice.Report.Null.StationaryLaw

/-! Multilinear real coordinates of the stationary expectation,
with a separate radial level on every input. -/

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

def realTable (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (d : τ → ℝ) (z : Grid (τ × Fin 3)) :
    ContinuousMultilinearMap ℝ (fun i => Frame A hμ hcf (d i)) ℝ :=
  many (V := fun i => Frame A hμ hcf (d i)) (meanToMark ℓ) (markToMean l)
    (fun i => Frame.input G (d i)) z

def realCoupling (d : τ → ℝ) :
    ContinuousMultilinearMap ℝ (fun i => Frame A hμ hcf (d i)) ℝ ≃L[ℝ]
      ContinuousMultilinearMap ℝ (fun i => Frame A hμ hcf (d i)) ℝ :=
  manyCoupling (V := fun i => Frame A hμ hcf (d i)) (fun i => Frame.transfer G (d i))
    (ContinuousLinearEquiv.refl ℝ ℝ)

theorem realTable_apply (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (d : τ → ℝ) (z : Grid (τ × Fin 3)) (v : ∀ i, Frame A hμ hcf (d i)) :
    realTable G ℓ l d z v =
      l (ℓ (bundle fun i => shiftA A P.menu.A (placeGrid z i) (Frame.input G (d i) (v i)))) := by
  exact Arc.markToMean_apply l ℓ _

theorem real_normalized (ℓ : Arc.Local A P.menu.A →ₗ[A] A) (l : A →ₗ[ℝ] ℝ)
    (d : τ → ℝ) (k : ℕ) (z : Grid (τ × Fin 3)) (v : ∀ i, Frame A hμ hcf (d i)) :
    normalized (realCoupling G d) (realTable G ℓ l d) k z v =
      l (ℓ (bundle fun i => shiftA A P.menu.A (placeGrid z i)
        (Frame.input G (d i) (((Frame.transfer G (d i)).symm.toContinuousLinearMap^k) (v i))))) := by
  induction k generalizing v with
  | zero =>
    simp only [normalized,pow_zero,one_apply_eq_self]
    exact realTable_apply G ℓ l d z v
  | succ k ih =>
    rw [normalized,pow_succ',mul_apply_eq_comp]
    change normalized (realCoupling G d) (realTable G ℓ l d) k z
      (fun i => (Frame.transfer G (d i)).symm (v i)) = _
    rw [ih]
    simp only [pow_succ,mul_apply_eq_comp]
    rfl

theorem critical_real [DecidableEq τ] [Nontrivial τ]
    (hq : Resampling.realPart B q = encoded P μ K w a)
    (hc : Resampling.RegularEnergy w a q) (ht : T.Matches D q) (ho : Odd n)
    (hℓ : StationaryLaw B w a q (Arc.Posterior.reverse w a q T) P.menu.flip ψ ℓ)
    (l : A →ₗ[ℝ] ℝ) (d : τ → ℝ) :
    Scheme n (separation τ) (realCoupling G d) (realTable G ℓ l d) := by
  refine critical_many_scheme (H := ℝ) (L := meanToMark ℓ) (π := markToMean l)
    (V := fun i => Frame A hμ hcf (d i)) (J := fun i => Frame.input G (d i))
    (X := fun i => Frame.transfer G (d i)) (F := ContinuousLinearEquiv.refl ℝ ℝ)
    G hq hc ht ho (Arc.MeanContinuous.scalar hℓ.continuous) ?_ ?_ (fun i => Frame.right G (d i))
  · intro Y hY
    rw [meanToMark,LinearMap.comp_apply,hℓ.kill Y hY,map_zero]
  intro Y
  rw [Arc.markToMean_apply,Arc.markToMean_apply,hℓ.invariant]
  rfl

def outerLevel {ι : Type*} (e : ℝ) : Option ι → ℝ
  | none => e
  | some _ => 3

end UniqueCFT.Report.Profile
end
