module

public import UniqueCFT.Lattice.Strip.Window.Density.Physical
import Mathlib.Tactic.Ring

/-! The true spin-law error controls the reference-law error required
by the Gram approximation. The comparison uses a single uniform inverse
density bound and no change to the test matrix. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

open Mixing

variable (ν : CriticalState)

theorem exists_coord (w : b.Boundary × b.Rest) (z : Pattern p.first × Pattern p.second) :
    ∃ x : PlaneSite → Bool, b.label x = w ∧ core p x = z := by
  let t := b.coord.symm (w, z)
  let x := extendSpin b.volume t
  have he : readPattern b.volume x = t := by
    funext i
    simp [x, extendSpin, readPattern, i.property]
  have h : (b.label x, core p x) = (w, z) := by
    rw [← b.coord_read, he]
    exact b.coord.apply_symm_apply _
  exact ⟨x, Prod.mk.inj h⟩

theorem distribution_eq (w : b.Boundary × b.Rest) (z : Pattern p.first × Pattern p.second) :
    b.distribution ν w z = (b.model ν).p w * (b.model ν).g w.1 z ^ 2 * (b.model ν).D w z ^ 2 := by
  obtain ⟨x, rfl, rfl⟩ := b.exists_coord w z
  have h : 0 < (b.model ν).p (b.label x) :=
    (spinWeights (planeLaw ν) p.disjoint b.contain b.records (planeLaw_weight_pos ν)).hp _
  have hg : 0 < (b.model ν).g (b.label x).1 (core p x) :=
    (spinWeights (planeLaw ν) p.disjoint b.contain b.records (planeLaw_weight_pos ν)).hg _ _
  rw [relative_read]
  exact (mul_div_cancel₀ _ (mul_pos h (sq_pos_of_pos hg)).ne').symm

theorem error_le {C : ℝ}
    (hb : ∀ x, 1 ≤ C * (b.model ν).D (b.label x) (core p x) ^ 2)
    (F : b.Boundary × b.Rest → Pattern p.first × Pattern p.second → ℝ) :
    (∑ w, (b.model ν).p w * ∑ z, (b.model ν).g w.1 z ^ 2 *
      ((b.model ν).D w z - F w z) ^ 2) ≤
    C * ∫ x, ((b.model ν).D (b.label x) (core p x) - F (b.label x) (core p x)) ^ 2
      ∂(planeLaw ν).toMeasure := by
  rw [b.distribution_integral ν (fun w z => ((b.model ν).D w z - F w z) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  obtain ⟨x, hw, hz⟩ := b.exists_coord w z
  have hx := hb x
  rw [hw, hz] at hx
  rw [distribution_eq]
  refine le_trans (le_mul_of_one_le_left (mul_nonneg ((b.model ν).nonneg w)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))) hx) ?_
  exact le_of_eq (by ring)

theorem distribution_integral_sample {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {σ : Ω → (PlaneSite → Bool)} (hσ : MeasurePreserving σ μ (planeLaw ν).toMeasure)
    (F : b.Boundary × b.Rest → Pattern p.first × Pattern p.second → ℝ) :
    (∫ ω, F (b.label (σ ω)) (core p (σ ω)) ∂μ) =
      ∫ x, F (b.label x) (core p x) ∂(planeLaw ν).toMeasure := by
  let f (x : PlaneSite → Bool) := F (b.label x) (core p x)
  have hm : Measurable f :=
    (measurable_of_finite (fun z => F (b.coord z).1 (b.coord z).2)).comp
      (show Measurable (readPattern b.volume) from
        Measurable.of_eval fun i => measurable_pi_apply i.val)
  change (∫ ω, f (σ ω) ∂μ) = ∫ x, f x ∂(planeLaw ν).toMeasure
  rw [← integral_map hσ.measurable.aemeasurable hm.aestronglyMeasurable, hσ.map_eq]

end Buffer


end UniqueCFT.StripWindow
end
