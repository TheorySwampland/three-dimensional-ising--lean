module

public import StressTensor.IsingIII.EvenPair.Mode
public import StressTensor.IsingIII.EvenPair.Radial.Main
import Mathlib.Tactic.Linarith

/-! Spin reversal and its even projection on a local input. The
constant component uses the actual marginal, with no change of law. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Radial

open MeasureTheory UniqueCFT.Radial UniqueCFT.Signed UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped RealInnerProductSpace

abbrev Window (μ : FieldLaw) (X : Plane.Place) (h : ℝ) :=
  localSpace μ (insideAt (Plane.join 0 X) h)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (X : Plane.Place) (h : ℝ)

def flipMap : Window μ X h →L[ℝ] Window μ X h :=
  ((spinLp hμ).toContinuousLinearMap.comp (Window μ X h).subtypeL).codRestrict _
    (fun f => spinLp_local hμ f.property)

theorem flipMap_apply (f : Window μ X h) :
    (flipMap hμ X h f).val = spinLp hμ f.val := rfl

theorem flipMap_twice (f : Window μ X h) : flipMap hμ X h (flipMap hμ X h f) = f :=
  Subtype.ext (spinLp_twice hμ f.val)

theorem flipMap_isometry (f : Window μ X h) : ‖flipMap hμ X h f‖ = ‖f‖ :=
  (spinLp hμ).norm_map f.val

def evenInput : Window μ X h →L[ℝ] Window μ X h :=
  (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + flipMap hμ X h)

theorem evenInput_eq :
    evenInput hμ X h = (2:ℝ)⁻¹ • (ContinuousLinearMap.id ℝ _ + flipMap hμ X h) := rfl

theorem evenInput_apply (f : Window μ X h) :
    evenInput hμ X h f = (2:ℝ)⁻¹ • (f + flipMap hμ X h f) := rfl

theorem evenInput_fixed (f : Window μ X h) :
    spinLp hμ (evenInput hμ X h f).val = (evenInput hμ X h f).val := by
  rw [← flipMap_apply, evenInput_apply, map_smul, map_add, flipMap_twice, add_comm]

theorem evenInput_bound (f : Window μ X h) : ‖evenInput hμ X h f‖ ≤ ‖f‖ := by
  rw [evenInput_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr zero_lt_two)]
  have hn := norm_add_le f (flipMap hμ X h f)
  rw [flipMap_isometry] at hn
  linarith only [hn]

theorem evenInput_norm : ‖evenInput hμ X h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f =>
    (evenInput_bound hμ X h f).trans_eq (one_mul _).symm

variable (μ) in
def vacuumCoeff : Window μ X h →L[ℝ] ℝ :=
  (innerSL ℝ (vacuum μ).val).comp (Window μ X h).subtypeL

variable (μ) in
theorem vacuumCoeff_apply (f : Window μ X h) :
    vacuumCoeff μ X h f = ∫ ω, f.val ω ∂μ.toMeasure := by
  rw [integral_vector]
  exact real_inner_comm f.val (vacuum μ).val

theorem vacuum_local (μ : FieldLaw) (U : Set (Point 2)) :
    (vacuum μ).val ∈ localSpace μ U :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    (aestronglyMeasurable_const.congr (Lp.coeFn_const 2 μ.toMeasure (1:ℝ)).symm)

theorem vacuum_norm (μ : FieldLaw) : ‖(vacuum μ).val‖ = 1 := by
  change ‖Lp.const 2 μ.toMeasure (1:ℝ)‖ = 1
  rw [Lp.norm_const _ _ _ (by norm_num)]
  simp

theorem vacuum_spin : spinLp hμ (vacuum μ).val = (vacuum μ).val := by
  apply Lp.ext
  refine ((spinLp_ae hμ _).trans
    ((neg_preserving hμ).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_const 2 μ.toMeasure (1:ℝ)))).trans ?_
  exact (Lp.coeFn_const 2 μ.toMeasure (1:ℝ)).symm

variable (μ) in
theorem vacuumCoeff_norm : ‖vacuumCoeff μ X h‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  exact (norm_inner_le_norm (𝕜 := ℝ) (vacuum μ).val f.val).trans_eq
    (congrArg (· * ‖f‖) (vacuum_norm μ))

variable (μ) in
def vacuumMap (u : ℝ) : Window μ X h →L[ℝ] Window μ X u :=
  (vacuumCoeff μ X h).smulRight ⟨(vacuum μ).val, vacuum_local μ _⟩

variable (μ) in
theorem vacuumMap_apply (u : ℝ) (f : Window μ X h) :
    (vacuumMap μ X h u f).val = vacuumCoeff μ X h f • (vacuum μ).val := rfl

variable (μ) in
theorem vacuumMap_norm (u : ℝ) : ‖vacuumMap μ X h u‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  change ‖vacuumCoeff μ X h f • (vacuum μ).val‖ ≤ _
  rw [norm_smul, vacuum_norm, mul_one]
  exact (vacuumCoeff μ X h).le_of_opNorm_le (vacuumCoeff_norm μ X h) f

end StressTensor.IsingIII.EvenPair.Radial
end
