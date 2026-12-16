module

public import UniqueCFT.Lattice.Strip.Window.PositiveLimit

/-! Convergence of the likelihood for a fixed positive cut. The four
ordinary kernels are evaluated on the original samples. They need not
use the same separating boxes. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
namespace Likelihood

variable {ι Ω : Type*} [DecidableEq ι] [MeasurableSpace Ω]
    {ν : ProbabilityMeasure (ι → Bool)} {μ : Measure Ω}
    {σ : ℕ → Ω → (ι → Bool)} {S L R F : ℕ → Finset ι}

/-- A joint-sample limit of a pair of separated records. -/
def KernelLimit (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (A B : ℕ → Finset ι) : Prop :=
  PositiveLimit μ (fun n ω => kernel ν (A n) (B n) (σ n ω))

/-- The four separated pairs for one fixed omitted strip. -/
structure Four (ν : ProbabilityMeasure (ι → Bool)) (μ : Measure Ω)
    (σ : ℕ → Ω → (ι → Bool)) (S L R F : ℕ → Finset ι) : Prop where
  full : KernelLimit ν μ σ (fun n => S n ∪ L n) (fun n => R n ∪ F n)
  middle : KernelLimit ν μ σ L R
  left : KernelLimit ν μ σ (fun n => S n ∪ L n) R
  right : KernelLimit ν μ σ L (fun n => R n ∪ F n)

variable [IsFiniteMeasure μ]

theorem Four.limit (h : Four ν μ σ S L R F) (hp : Positive ν)
    (hm : ∀ n, Measurable (σ n)) :
    PositiveLimit μ (fun n ω => ratio ν (S n) (L n ∪ R n) (F n) (σ n ω)) := by
  have hk (A B : ℕ → Finset ι) (n : ℕ) :
      Measurable (fun ω => kernel ν (A n) (B n) (σ n ω)) :=
    (measurable_kernel ν _ _).comp (hm n)
  let A := fun n => S n ∪ L n
  let B := fun n => R n ∪ F n
  have h₁ n := (hk A B n).mul (hk L R n)
  have h₂ n := (hk A R n).mul (hk L B n)
  have hu := PositiveLimit.mul h.full h.middle (fun n => (h₁ n).aestronglyMeasurable)
  have hv := PositiveLimit.mul h.left h.right (fun n => (h₂ n).aestronglyMeasurable)
  refine (hu.div hv (fun n => ((h₁ n).div (h₂ n)).aestronglyMeasurable)).congr ?_
  exact .of_forall fun n => .of_forall fun ω =>
    (four hp (S n) (L n) (R n) (F n) (σ n ω)).symm

end Likelihood

end UniqueCFT.StripWindow
end
