module

public import StressTensor.Affine.Score
public import UniqueCFT.Lattice.Mixing.GermMoment
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Explicit conditional means on the original finite spin record.
An exterior weight only has to be integrable. Null patterns do not
require any choice of a conditional distribution. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Translation

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Entropy (Pattern readPattern cylinder measurableSet_cylinder)
open UniqueCFT.Transfer (record atom integral_record reads_pattern)
open UniqueCFT.Mixing (SpinLocal)

variable (ν : CriticalState) (D : Finset Site) (G : SpinConfiguration → ℝ)

def recordValue (a : Pattern D) :=
  (∫ σ in cylinder a, G σ ∂ν.val.toMeasure) / atom ν D a

def conditional (σ : SpinConfiguration) := recordValue ν D G (readPattern D σ)

theorem conditional_local : SpinLocal D (conditional ν D G) :=
  fun σ τ h => congrArg (recordValue ν D G) (reads_pattern D σ τ h)

theorem conditional_abs (σ : SpinConfiguration) :
    |conditional ν D G σ| ≤ conditional ν D (fun τ => |G τ|) σ := by
  unfold conditional recordValue
  rw [abs_div, abs_of_nonneg (show 0 ≤ atom ν D _ from measureReal_nonneg)]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs measureReal_nonneg

theorem recordValue_mass (a : Pattern D) :
    atom ν D a * recordValue ν D G a = ∫ σ in cylinder a, G σ ∂ν.val.toMeasure := by
  unfold recordValue
  by_cases ha : atom ν D a = 0
  · have h : ν.val.toMeasure (cylinder a) = 0 := by
      exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp ha
    rw [ha,zero_mul,setIntegral_measure_zero _ h]
  exact mul_div_cancel₀ _ ha

variable {ν D G} {F : SpinConfiguration → ℝ}

theorem conditional_pair (hg : Integrable G ν.val.toMeasure) (hf : SpinLocal D F) :
    (∫ σ, conditional ν D G σ * F σ ∂ν.val.toMeasure) =
      ∫ σ, G σ * F σ ∂ν.val.toMeasure := by
  obtain ⟨f,rfl⟩ := hf.exists_test
  have hF (a : Pattern D) : IntegrableOn (fun σ => G σ * f (readPattern D σ))
      (cylinder a) ν.val.toMeasure := by
    have he : (fun σ => G σ * f (readPattern D σ)) =ᵐ[ν.val.toMeasure.restrict (cylinder a)]
        (fun σ => G σ * f a) := by
      filter_upwards [ae_restrict_mem (measurableSet_cylinder a)] with σ hσ
      rw [show readPattern D σ = a from hσ]
    exact ((hg.mul_const _).restrict).congr he.symm
  have hd : Pairwise (Function.onFun Disjoint (UniqueCFT.Entropy.cylinder (s := D))) :=
    fun a b hab => Set.disjoint_left.mpr fun _ hx hy => hab (Eq.trans (Eq.symm hx) hy)
  have hu : (⋃ a : Pattern D, cylinder a) = Set.univ :=
    Set.eq_univ_of_forall fun σ => Set.mem_iUnion.mpr ⟨readPattern D σ,rfl⟩
  have hi := integral_iUnion_fintype measurableSet_cylinder hd hF
  rw [hu,setIntegral_univ] at hi
  refine (integral_record ν D (fun a => recordValue ν D G a * f a)).trans ?_
  change _ = ∫ σ, G σ * f (readPattern D σ) ∂ν.val.toMeasure
  rw [hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, recordValue_mass, ← integral_mul_const]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem (measurableSet_cylinder a)] with σ hσ
  rw [show readPattern D σ = a from hσ]

end StressTensor.Affine.Translation
end

