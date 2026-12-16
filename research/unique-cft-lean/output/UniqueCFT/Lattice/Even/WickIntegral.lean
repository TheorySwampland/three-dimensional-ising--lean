module

public import UniqueCFT.Lattice.Even.Wick
public import UniqueCFT.Lattice.Even.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Function.L2Space

/-! Square-integrability of the labelled Wick majorant. A pairing splits
the product volume into independent two-point blocks. The singular
power on each such block is locally square-integrable in dimension three. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Sampling

open MeasureTheory QFTInfra.Foundation

variable {k : ℕ} {β : ℝ}

/-- Product volume on the physical observation ball. -/
abbrev configurationVolume (R : ℝ) (n : ℕ) : Measure (Config 2 n) :=
  Measure.pi (fun _ : Fin n => localVolume R)

/-- Group volume coordinates by row, without assuming that the
one-coordinate measure is normalized. -/
theorem measurePreserving_rows {X I J : Type*} [MeasurableSpace X] [Fintype I] [Fintype J]
    (μ : Measure X) [SigmaFinite μ] :
    MeasurePreserving (MeasurableEquiv.curry I J X)
      (Measure.pi fun _ : I × J => μ)
      (Measure.pi fun _ : I => Measure.pi fun _ : J => μ) := by
  apply MeasurePreserving.symm (MeasurableEquiv.curry I J X).symm
  refine ⟨(MeasurableEquiv.curry I J X).symm.measurable, (Measure.pi_eq fun S hS => ?_).symm⟩
  have he : (MeasurableEquiv.curry I J X).symm ⁻¹' Set.univ.pi S =
      Set.univ.pi (fun i => Set.univ.pi fun j => S (i, j)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
      MeasurableEquiv.coe_curry_symm, Prod.forall]
    rfl
  rw [MeasurableEquiv.map_apply, he, Measure.pi_pi, Fintype.prod_prod_type]
  exact Finset.prod_congr rfl fun _ _ => Measure.pi_pi _ _

/-- Group the insertion coordinates into the pairs prescribed by e. -/
theorem measurePreserving_pairs (R : ℝ) (e : PairLabel k ≃ Fin (k * 2)) :
    MeasurePreserving (fun x : Config 2 (k * 2) => fun i j => x (e (i, j)))
      (configurationVolume R (k * 2)) (Measure.pi fun _ : Fin k => configurationVolume R 2) :=
  (measurePreserving_rows (localVolume R)).comp
    (measurePreserving_piCongrLeft (fun _ : Fin (k * 2) => localVolume R) e).symm

/-- A single block, with the strict upper exponent used only here. -/
theorem integrable_pair_sq (hβ : β < 3 / 2) (C R : ℝ) :
    Integrable (fun x : Config 2 2 => (C * ‖x 1 - x 0‖ ^ (-β)) ^ 2)
      (configurationVolume R 2) := by
  have hi := (measurePreserving_finTwoArrow (localVolume R)).integrable_comp_of_integrable
    ((integrable_difference_rpow (by linarith : 2 * β < 3) R).const_mul (C ^ 2))
  refine hi.congr (Filter.Eventually.of_forall fun x => ?_)
  change C ^ 2 * ‖x 1 - x 0‖ ^ (-(2 * β)) = (C * ‖x 1 - x 0‖ ^ (-β)) ^ 2
  rw [mul_pow, ← Real.rpow_mul_natCast (norm_nonneg _)]
  rw [show -(2 * β) = -β * ((2 : ℕ) : ℝ) by norm_num; ring]

/-- The product of pair factors on any matching belongs to L². -/
theorem memLp_pairedProduct (hβ : β < 3 / 2) (C R : ℝ)
    (e : PairLabel k ≃ Fin (k * 2)) :
    MemLp (fun x : Config 2 (k * 2) =>
      ∏ i, C * ‖x (e (i, 1)) - x (e (i, 0))‖ ^ (-β)) 2 (configurationVolume R (k * 2)) := by
  apply (memLp_two_iff_integrable_sq (by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_prod
    intro i _
    fun_prop)).mpr
  have hi := Integrable.fintype_prod (μ := fun _ : Fin k => configurationVolume R 2)
    (f := fun _ x => (C * ‖x 1 - x 0‖ ^ (-β)) ^ 2) (fun _ => integrable_pair_sq hβ C R)
  simp_rw [Finset.prod_pow] at hi
  exact (measurePreserving_pairs R e).integrable_comp_of_integrable hi

/-- The labelled majorant used at even order 2k. -/
def wickMajorant (β C : ℝ) (k : ℕ) (x : Config 2 (k * 2)) : ℝ :=
  pairedSum k fun i j => C * ‖x j - x i‖ ^ (-β)

theorem memLp_wickMajorant (hβ : β < 3 / 2) (C R : ℝ) (k : ℕ) :
    MemLp (wickMajorant β C k) 2 (configurationVolume R (k * 2)) := by
  unfold wickMajorant pairedSum
  apply MemLp.const_mul
  exact memLp_finsetSum _ fun π _ => memLp_pairedProduct hβ C R (π.trans finProdFinEquiv)

end UniqueCFT.Sampling
end
