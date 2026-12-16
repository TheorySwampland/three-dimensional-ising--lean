module

public import UniqueCFT.Field.Coupling.Local
public import QFTModel.Ising3D.QuantumFieldTheory.Definition
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable
import IsingI.Moments

/-! Ordered positive-time real smearings on the actual field law.
Degree zero is included, with the empty product equal to the vacuum. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory

def positiveTime : Set (Point 2) := {x | 0 < x 0}

structure OrderedTest (n : ℕ) where
  f : Fin n → RealTest
  compact : ∀ i, HasCompactSupport (⇑(f i))
  positive : ∀ i, ∀ x ∈ tsupport (⇑(f i)), 0 < x 0
  ordered : ∀ i j, i < j → ∀ x ∈ tsupport (⇑(f i)), ∀ y ∈ tsupport (⇑(f j)), x 0 < y 0

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {n : ℕ}

theorem field_product_memLp (hμ : IsSubsequentialScalingLimit ν p a μ)
    (f : Fin n → RealTest) :
    MemLp (fun ω : TemperedField => ∏ i, ω (f i)) 2 μ.toMeasure := by
  have hm : Continuous (fun ω : TemperedField => ∏ i, ω (f i)) :=
    continuous_finsetProd _ fun i _ => continuous_eval_const _
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simpa only [Fin.prod_univ_add (a := n) (b := n), Fin.append_left, Fin.append_right, sq]
    using ((IsingI.mixed_moments_converge ν p a μ hμ).1 (n + n) (Fin.append f f)).1

namespace OrderedTest

def eval (u : OrderedTest n) (ω : TemperedField) : ℂ := ↑(∏ i, ω (u.f i))

theorem measurable_eval (u : OrderedTest n) :
    Measurable[Coupling.localField positiveTime] u.eval :=
  Complex.continuous_ofReal.measurable.comp
    (Finset.measurable_prod _ fun i _ => Coupling.measurable_eval (u.compact i) (u.positive i))

theorem memLp (u : OrderedTest n) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    MemLp u.eval 2 μ.toMeasure := by
  have hm := field_product_memLp hμ u.f
  exact Complex.ofRealCLM.comp_memLp' hm

def vector (u : OrderedTest n) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    Lp ℂ 2 μ.toMeasure :=
  (u.memLp hμ).toLp _

theorem vector_ae (u : OrderedTest n) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    u.vector hμ =ᵐ[μ.toMeasure] u.eval := (u.memLp hμ).coeFn_toLp

theorem vector_mem (u : OrderedTest n) (hμ : IsSubsequentialScalingLimit ν p a μ) :
    u.vector hμ ∈ lpMeas ℂ ℂ (Coupling.localField positiveTime) 2 μ.toMeasure :=
  mem_lpMeas_iff_aestronglyMeasurable.mpr
    (u.measurable_eval.stronglyMeasurable.aestronglyMeasurable.congr (u.vector_ae hμ).symm)

def vectors (hμ : IsSubsequentialScalingLimit ν p a μ) : Set (Lp ℂ 2 μ.toMeasure) :=
  {v | ∃ (n : ℕ) (u : OrderedTest n), v = u.vector hμ}

end OrderedTest
end UniqueCFT
end
