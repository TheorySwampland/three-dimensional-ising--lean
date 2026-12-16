module

public import UniqueCFT.Field.TwoPoint
import IsingI.Moments
import NonzeroQFT.HankelPacket
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Translation invariance and the first Griffiths inequality bound the
second moment of a thin nonnegative test by packing disjoint translates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneRemoval

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (translationInvariantMoments_of_tangent shiftProbe)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}

/-- The squared norm of a single reading. -/
def second (μ : FieldLaw) (f : RealTest) := ∫ σ, (σ f) ^ 2 ∂μ.toMeasure

theorem second_nonneg (μ : FieldLaw) (f : RealTest) : 0 ≤ second μ f :=
  integral_nonneg fun _ => sq_nonneg _

variable (hμ : IsSubsequentialScalingLimit ν p a μ)
include hμ

theorem pair_integrable (f g : RealTest) :
    Integrable (fun σ : TemperedField => σ f * σ g) μ.toMeasure := by
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using ((IsingI.mixed_moments_converge ν p a μ hμ).1 2 ![f, g]).1

theorem square_integrable (f : RealTest) :
    Integrable (fun σ : TemperedField => (σ f) ^ 2) μ.toMeasure := by
  simpa only [sq] using pair_integrable hμ f f

theorem pair_nonneg {f g : RealTest} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ ∫ σ : TemperedField, σ f * σ g ∂μ.toMeasure := by
  have h := mixed_moment_nonneg hμ ![f, g] (by
    intro i x
    fin_cases i
    · exact hf x
    · exact hg x)
  simpa only [mixedMoment, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.head_cons] using h

theorem second_translate (f : RealTest) (v : Point 2) :
    second μ (f.compSubConstCLM ℝ v) = second μ f := by
  have h := translationInvariantMoments_of_tangent ν (IsingI.asProbe p) hμ.1
    (IsingI.weighted_growth ν p hμ.1) (IsingI.mixed_moments_converge ν p a μ hμ).1
  simpa only [ConstructiveQFT.Model.Ising3D.ScalingLimit.mixedMoment,
    Fin.prod_const, shiftProbe, second] using h 2 (fun _ => f) v

theorem second_mono {f g : RealTest} (h : ∀ x, |f x| ≤ g x) :
    second μ f ≤ second μ g := by
  have hp : 0 ≤ ∫ σ : TemperedField, σ (g + f) * σ (g - f) ∂μ.toMeasure :=
    pair_nonneg hμ (fun x => by
      change 0 ≤ g x + f x
      linarith [(abs_le.mp (h x)).1])
      (fun x => sub_nonneg.mpr (abs_le.mp (h x)).2)
  apply sub_nonneg.mp
  rw [second, second, ← integral_sub (square_integrable hμ g) (square_integrable hμ f)]
  simpa only [map_add, map_sub, ← sq_sub_sq] using hp

theorem second_add {f g : RealTest} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    second μ f + second μ g ≤ second μ (f + g) := by
  have hp := pair_nonneg hμ hf hg
  have hq (σ : TemperedField) :
      (σ (f + g)) ^ 2 = (σ f) ^ 2 + (σ g) ^ 2 + 2 * (σ f * σ g) := by
    rw [map_add]
    ring
  unfold second
  simp_rw [hq]
  have hi : Integrable (fun σ : TemperedField => (σ f) ^ 2 + (σ g) ^ 2) μ.toMeasure :=
    (square_integrable hμ f).add (square_integrable hμ g)
  rw [integral_add hi
      ((pair_integrable hμ f g).const_mul 2),
    integral_add (square_integrable hμ f) (square_integrable hμ g), integral_const_mul]
  linarith only [hp]

theorem second_sum {ι : Type*} (s : Finset ι) (f : ι → RealTest)
    (hf : ∀ i x, 0 ≤ f i x) :
    ∑ i ∈ s, second μ (f i) ≤ second μ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using second_nonneg μ (0 : RealTest)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    refine (add_le_add le_rfl ih).trans (second_add hμ (hf i) ?_)
    intro x
    rw [sum_apply]
    exact Finset.sum_nonneg fun j _ => hf j x

end UniqueCFT.PlaneRemoval
end
