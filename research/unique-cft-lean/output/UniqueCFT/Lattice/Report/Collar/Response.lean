module

public import UniqueCFT.Lattice.Report.Collar.Density
public import UniqueCFT.Lattice.Report.Table
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Prod

/-! Convergence of response probabilities on the same spin sample
determines the joint report table. No convergence of a likelihood-ratio
matrix needs to be imposed on top of this. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Collar

open MeasureTheory Entropy Mixing
open Entropy.Transfer (pair triple)
open ConstructiveQFT.Model.Ising3D.ScalingLimit

open Filter
open UniqueCFT.Transfer (Copies)
open scoped Topology

variable {Ω U V : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype U] [Fintype V] {ν : CriticalState}
    {P : ℕ → Instrument U} {Q : ℕ → Instrument V}

/-- A finite channel evaluated on a sequence of microscopic samples. -/
structure Response (μ : Measure Ω) (σ : ℕ → Ω → SpinConfiguration) (P : ℕ → Instrument U) where
  limit : Ω → Law U
  converges : ∀ᵐ ω ∂μ, ∀ u, Tendsto
    (fun n => ((P n).kernel (σ n ω)).mass u) atTop (𝓝 ((limit ω).mass u))

variable {σ : ℕ → Ω → SpinConfiguration}

namespace Response

/-- Continuous functions of any jointly convergent finite list of
magnetic probes are admissible. -/
def of_continuous {E : Type*} [TopologicalSpace E]
    (read : ℕ → SpinConfiguration → E) (z : Ω → E) (f : E → Law U)
    (ht : ∀ᵐ ω ∂μ, Tendsto (fun n => read n (σ n ω)) atTop (𝓝 (z ω)))
    (hf : ∀ u, Continuous (fun x => (f x).mass u))
    (he : ∀ n η, (P n).kernel η = f (read n η)) :
    Response μ σ P where
  limit ω := f (z ω)
  converges := by
    filter_upwards [ht] with ω hw
    intro u
    simp only [he]
    exact ((hf u).tendsto _).comp hw

def pair (p : Response μ σ P) (q : Response μ σ Q) :
    Response μ σ (fun n => (P n).together (Q n)) where
  limit ω := (p.limit ω).pair (q.limit ω)
  converges := by
    filter_upwards [p.converges, q.converges] with ω hp hq
    intro z
    exact (hp z.1).mul (hq z.2)

variable [IsProbabilityMeasure μ]

theorem tendsto_mass (p : Response μ σ P)
    (h : ∀ n, MeasurePreserving (σ n) μ ν.val.toMeasure) (u : U) :
    Tendsto (fun n => ((P n).law ν.val).mass u) atTop
      (𝓝 (∫ ω, (p.limit ω).mass u ∂μ)) ∧
      0 < ∫ ω, (p.limit ω).mass u ∂μ := by
  let F := fun n ω => ((P n).kernel (σ n ω)).mass u
  let G := fun ω => (p.limit ω).mass u
  have hl (n : ℕ) : Measurable (fun η => ((P n).kernel η).mass u) :=
    measurable_of_finite_support _ _ ((P n).locality u)
  have hm (n : ℕ) : AEStronglyMeasurable (F n) μ :=
    ((hl n).comp (h n).measurable).aestronglyMeasurable
  have ht : ∀ᵐ ω ∂μ, Tendsto (fun n => F n ω) atTop (𝓝 (G ω)) :=
    p.converges.mono fun _ hw => hw u
  have bound {L : Law U} : ‖L.mass u‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (L.positive u)]
    exact L.le_one u
  have hi : Integrable G μ :=
    (integrable_const (μ := μ) (1 : ℝ)).mono'
      (aestronglyMeasurable_of_tendsto_ae atTop hm ht)
      (Eventually.of_forall fun _ => bound)
  constructor
  · refine (tendsto_integral_of_dominated_convergence (μ := μ)
      (fun _ => (1 : ℝ)) hm (integrable_const _)
      (fun _ => Eventually.of_forall fun _ => bound) ht).congr ?_
    intro n
    rw [show (∫ ω, F n ω ∂μ) =
        ∫ η, ((P n).kernel η).mass u ∂Measure.map (σ n) μ from
        (integral_map (h n).measurable.aemeasurable (hl n).aestronglyMeasurable).symm,
      (h n).map_eq]
    rfl
  · have he : Function.support G = Set.univ :=
      Set.eq_univ_of_forall fun ω => ((p.limit ω).positive u).ne'
    change 0 < ∫ ω, G ω ∂μ
    rw [integral_pos_iff_support_of_nonneg (fun ω => ((p.limit ω).positive u).le) hi,
      he, measure_univ]
    exact zero_lt_one

/-- Evaluate both channels on the first sample for their joint table,
but retain the second sample for the independent product draw. -/
def stable (Z : Copies μ ν)
    (p : Response μ (fun n ω => (Z.sample n ω).1) P)
    (q : Response μ (fun n ω => (Z.sample n ω).1) Q)
    (q' : Response μ (fun n ω => (Z.sample n ω).2) Q) : Stable ν Z P Q where
  left ω u := (p.limit ω).mass u
  right ω v := (q'.limit ω).mass v
  table z := (∫ ω, ((p.limit ω).pair (q.limit ω)).mass z ∂μ) /
    ((∫ ω, (p.limit ω).mass z.1 ∂μ) * (∫ ω, (q.limit ω).mass z.2 ∂μ))
  left_limit := p.converges
  right_limit := q'.converges
  table_limit := by
    intro z
    have h (n : ℕ) :
        MeasurePreserving (fun ω => (Z.sample n ω).1) μ ν.val.toMeasure :=
      measurePreserving_fst.comp (Z.law n)
    obtain ⟨hp, hpp⟩ := p.tendsto_mass (ν := ν) h z.1
    obtain ⟨hq, hqq⟩ := q.tendsto_mass (ν := ν) h z.2
    exact ((p.pair q).tendsto_mass (ν := ν) h z).1.div (hp.mul hq) (mul_pos hpp hqq).ne'

end Response

end UniqueCFT.Report.Collar
end
