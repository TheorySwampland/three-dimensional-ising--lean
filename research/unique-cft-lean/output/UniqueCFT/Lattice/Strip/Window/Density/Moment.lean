module

public import UniqueCFT.Lattice.Strip.Window.Density.Error
public import UniqueCFT.Entropy.Kosaki.GermPrediction
import Mathlib.Tactic.Ring

/-! The conditional Gram matrix on each finite boundary pair. Its entries
are uniformly bounded and agree with the exact orthogonal prediction
of the two auxiliary readings on the original spin law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Transfer Likelihood

namespace Buffer

set_option synthInstance.maxSize 512

variable {p : Pair} (b : Buffer p)

open PatternWeights

variable (ν : CriticalState)

def moment (h g : b.Rest → ℝ) (a : b.Boundary) :=
  ∑ t, (b.model ν).p (a, t) * h t * g t

theorem total_pos (a : b.Boundary) :
    0 < ∑ t, PatternWeights.exterior (b.distribution ν) (a, t) :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos
    (fun _ _ => planeLaw_weight_pos ν _) Finset.univ_nonempty) Finset.univ_nonempty

theorem sum_aux (a : b.Boundary) : ∑ t, (b.model ν).p (a, t) = 1 := by
  change ∑ t, auxiliary (b.distribution ν) (a, t) = 1
  simp only [auxiliary, ← Finset.sum_div, div_self (b.total_pos ν a).ne']

theorem moment_bound {h g : b.Rest → ℝ} (hh : ∀ t, |h t| ≤ 1)
    (hg : ∀ t, |g t| ≤ 1) (a : b.Boundary) : |b.moment ν h g a| ≤ 1 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_ (b.sum_aux ν a).le)
  refine Finset.sum_le_sum fun t _ => ?_
  rw [abs_mul, abs_mul, abs_of_nonneg ((b.model ν).nonneg _)]
  exact (mul_le_of_le_one_right (mul_nonneg ((b.model ν).nonneg _) (abs_nonneg _))
    (hg _)).trans (mul_le_of_le_one_right ((b.model ν).nonneg _) (hh _))

theorem moment_mul (h g : b.Rest → ℝ) (a : b.Boundary) :
    (∑ t, PatternWeights.exterior (b.distribution ν) (a, t)) * b.moment ν h g a =
      ∑ t, PatternWeights.exterior (b.distribution ν) (a, t) * (h t * g t) := by
  rw [moment, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  let k := ∑ s, PatternWeights.exterior (b.distribution ν) (a, s)
  change k * (PatternWeights.exterior (b.distribution ν) (a, t) / k * h t * g t) = _
  rw [← mul_assoc, ← mul_assoc, mul_div_cancel₀ _ (show k ≠ 0 from (b.total_pos ν a).ne'),
    mul_assoc]

theorem moment_test (h g : b.Rest → ℝ) (f : b.Boundary → ℝ) :
    (∫ x, b.moment ν h g (b.label x).1 * f (b.label x).1 ∂(planeLaw ν).toMeasure) =
      ∫ x, (h (b.label x).2 * g (b.label x).2) * f (b.label x).1 ∂(planeLaw ν).toMeasure := by
  rw [b.distribution_integral ν (fun w _ => b.moment ν h g w.1 * f w.1),
    b.distribution_integral ν (fun w _ => (h w.2 * g w.2) * f w.1)]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [← Finset.sum_mul]
  change (∑ t, PatternWeights.exterior (b.distribution ν) (a, t)) * (b.moment ν h g a * f a) =
    ∑ t, PatternWeights.exterior (b.distribution ν) (a, t) * (h t * g t * f a)
  rw [← mul_assoc, b.moment_mul, Finset.sum_mul]
  simp only [mul_assoc]

theorem moment_projection {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {σ : Ω → (PlaneSite → Bool)} (hσ : MeasurePreserving σ μ (planeLaw ν).toMeasure)
    (h g : b.Rest → ℝ) {x : Lp ℝ 2 μ}
    (hx : x =ᵐ[μ] fun z => h (readPattern b.rest (σ z)) * g (readPattern b.rest (σ z))) :
    let hz : Measurable (fun z => readPattern (b.first ∪ b.second) (σ z)) :=
      (show Measurable (readPattern (b.first ∪ b.second)) from
        Measurable.of_eval fun i => measurable_pi_apply i.val).comp hσ.measurable
    (recordSpace μ hz).starProjection x =ᵐ[μ] fun z => b.moment ν h g (b.label (σ z)).1 := by
  have hm (A : Finset PlaneSite) : Measurable (readPattern A) :=
    Measurable.of_eval fun i => measurable_pi_apply i.val
  let f := b.moment ν h g ∘ split b.separate rfl
  have he := record_projection_eq_of_sample hσ (hm (b.first ∪ b.second))
    (F := fun z => h (readPattern b.rest z) * g (readPattern b.rest z))
    ((measurable_of_finite (fun t => h t * g t)).comp (hm b.rest)) hx f
    (fun k => by
      have he (x) : (split b.separate rfl).symm (b.label x).1 =
          readPattern (b.first ∪ b.second) x :=
        (split b.separate rfl).symm_apply_apply (readPattern _ x)
      have ht := b.moment_test ν h g (k ∘ (split b.separate rfl).symm)
      simp only [Function.comp_apply, he] at ht
      exact ht)
  exact (congrArg (fun y : Lp ℝ 2 μ => (y : Ω → ℝ)) he).eventuallyEq.trans
    (recordMap_ae _ _ f)

end Buffer


end UniqueCFT.StripWindow
end
