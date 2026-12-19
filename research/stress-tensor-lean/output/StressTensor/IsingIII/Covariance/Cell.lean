module

public import StressTensor.Sampling
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Algebra.Order.Round

/-! Integration of absolutely summable data on the nearest-site cells
of a positive mesh, including infinite support. -/

@[expose] public section
namespace StressTensor.IsingIII.Covariance

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D

/-- Replacing each lattice value by a constant on its half-open cube
gives an integrable function with exactly the cell volume factor. -/
theorem integral_roundSite {a : ℝ} (ha : 0 < a) (f : Site → ℝ)
    (hf : Summable (fun z => |f z|)) :
    Integrable (fun x : Point 2 => f (roundSite a x)) volume ∧
    (∫ x : Point 2, f (roundSite a x)) = a ^ 3 * ∑' z, f z := by
  let E (z : Site) := {x : Point 2 | roundSite a x = z}
  have cell (z : Site) : E z = Set.univ.pi fun i =>
      Set.Ico (((z i : ℝ) - 1 / 2) * a) (((z i : ℝ) + 1 / 2) * a) := by
    ext x
    simp only [E, Set.mem_ofPred_eq, roundSite, funext_iff, round_eq_iff, Set.mem_Ico,
      le_div_iff₀ ha, div_lt_iff₀ ha, Set.mem_univ_pi]
  have hm (z : Site) : MeasurableSet (E z) := by
    rw [cell]
    exact MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hv (z : Site) : volume (E z) = ENNReal.ofReal a ^ 3 := by
    have width (t : ℝ) : (t + 1 / 2) * a - (t - 1 / 2) * a = a := by ring
    rw [cell, volume_pi_pi]
    simp only [Real.volume_Ico, width, Fin.prod_const]
  have hc (g : Site → ℝ) (z : Site) :
      Set.EqOn (fun x => g (roundSite a x)) (fun _ => g z) (E z) :=
    fun _ hx => congrArg g hx
  have he (g : Site → ℝ) (z : Site) :
      (∫ x in E z, g (roundSite a x)) = a ^ 3 * g z := by
    rw [setIntegral_congr_fun (hm z) (hc g z), setIntegral_const, Measure.real, hv,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal ha.le, smul_eq_mul]
  have hi (z : Site) : IntegrableOn (fun x => f (roundSite a x)) (E z) volume :=
    (integrableOn_const (C := f z) (by rw [hv]; finiteness)).congr_fun (hc f z).symm (hm z)
  have hs : Summable (fun z => ∫ x in E z, ‖f (roundSite a x)‖) := by
    refine (hf.mul_left (a ^ 3)).congr fun z => ?_
    simpa only [Real.norm_eq_abs] using (he (fun w => |f w|) z).symm
  have hU : ⋃ z, E z = Set.univ :=
    Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨roundSite a x, rfl⟩
  have hd : Pairwise (fun z w => Disjoint (E z) (E w)) :=
    fun _ _ h => Set.pairwiseDisjoint_fiber (roundSite a) Set.univ
      (Set.mem_univ _) (Set.mem_univ _) h
  have h := integrableOn_iUnion_of_summable_integral_norm hi hs
  refine ⟨by simpa only [hU, integrableOn_univ] using h, ?_⟩
  simpa only [hU, Measure.restrict_univ, he f, tsum_mul_left] using integral_iUnion hm hd h

end StressTensor.IsingIII.Covariance
