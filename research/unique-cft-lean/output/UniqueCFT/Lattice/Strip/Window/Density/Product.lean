module

public import UniqueCFT.Lattice.Strip.Window.Density.Prediction

/-! Bounded single-copy multipliers applied to a strongly convergent
two-copy Gram entry. The entry itself can be any convergent L² vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D Likelihood Coupling

namespace Density

set_option synthInstance.maxSize 512

variable {μ : FieldLaw} {F G : ℕ → Coupling.Space → ℝ}

open UniqueCFT.Transfer (germSpace)

abbrev jointLaw (μ : FieldLaw) := (law μ).prod (law μ)
abbrev injection (μ : FieldLaw) := Germ.embed (limit_law μ) (germSpace μ Set.univ)

theorem Scalar.product (f : Scalar μ F) (g : Scalar μ G)
    {x y : ℕ → Lp ℝ 2 (jointLaw μ)} {v : Germ.Plane μ}
    (hx : Tendsto x atTop (𝓝 (injection μ v)))
    (hy : ∀ n, y n =ᵐ[jointLaw μ] fun z => (F n z.1 * G n z.2) * x n z) :
    ∃ w : Germ.Plane μ, Tendsto y atTop (𝓝 (injection μ w)) := by
  obtain ⟨M, hM⟩ := Germ.multiplier (limit_law μ) (localGerm_le Set.univ)
    f.visible g.visible f.bounded g.bounded
  obtain ⟨K, hK, hf⟩ := f.bound
  obtain ⟨L, hL, hg⟩ := g.bound
  have h₁ : MeasurePreserving Prod.fst (jointLaw μ) (law μ) := measurePreserving_fst
  have h₂ : MeasurePreserving Prod.snd (jointLaw μ) (law μ) := measurePreserving_snd
  have hm (n : ℕ) : AEStronglyMeasurable
      (fun z => F n z.1 * G n z.2) (jointLaw μ) :=
    (((f.meas n).comp measurable_fst).mul ((g.meas n).comp measurable_snd)).aestronglyMeasurable
  have h₃ := pullback_measure h₁ f.meas f.limit
  have h₄ := pullback_measure h₂ g.meas g.limit
  have ht : TendstoInMeasure (jointLaw μ) (fun n z => F n z.1 * G n z.2)
      atTop (fun z => f.value z.1.1 * g.value z.2.1) :=
    binary_in_measure (· * ·) h₃ h₄ hm (.of_forall fun _ _ _ hu hv => hu.mul hv)
  refine ⟨M v, l2_mul_of_measure (m := fun n z => F n z.1 * G n z.2)
    (g := fun z => f.value z.1.1 * g.value z.2.1) (mul_nonneg hK hL) hm ?_ hx hy ht (hM v)⟩
  · filter_upwards [hf, hg] with n h h'
    refine .of_forall fun z => ?_
    rw [abs_mul]
    exact mul_le_mul (h _) (h' _) (abs_nonneg _) hK

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {r : UniqueCFT.Transfer.Realization ν p a μ} {u v : Planar.Patch}
    {hd : Disjoint (closure u.window) (closure v.window)}
    {V : ℕ → Finset PlaneSite} {hv : ∀ n, u.windowSites r.limit.1 n ∪ v.windowSites r.limit.1 n ⊆ V n}

namespace Term

variable (s t : Term r u v hd hv)

def meanVector (n : ℕ) :=
  splitMap (sample_law r n) (u.ringSites r.limit.1 n) (v.ringSites r.limit.1 n) (mean s t n)

theorem meanVector_ae (n : ℕ) :
    meanVector s t n =ᵐ[jointLaw μ] fun z =>
      mean s t n (readPattern (u.ringSites r.limit.1 n) (sample r n z.1),
        readPattern (v.ringSites r.limit.1 n) (sample r n z.2)) :=
  splitMap_ae (sample_law r n) _ _ (mean s t n)

theorem mean_strong : ∃ G : Germ.Plane μ, Tendsto (meanVector s t) atTop (𝓝 (injection μ G)) := by
  obtain ⟨G, ht⟩ := s.mean_independent t
  refine ⟨G, strong_of_bound zero_le_one ?_ (fun n _ => mean_bound s t n _)
    (meanVector_ae s t) EventuallyEq.rfl ht⟩
  exact fun n => (splitRead (sample_law r n) _ _).measurable (Function.curry (mean s t n))

end Term

end Density


end UniqueCFT.StripWindow
end
