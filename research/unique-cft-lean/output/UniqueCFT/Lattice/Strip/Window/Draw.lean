module

public import UniqueCFT.Lattice.Strip.Window.Model

/-! L² realization of a sequence of finite records on one coupling.

Every real function of two full finite records is the reading of a
unique vector in the vacuum chart. Approximation of the limiting space
therefore only requires scalar functions of the two observations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D
open Entropy.Transfer

section

variable {A D W U : Type*} [Fintype A] [Fintype D]
    {T : A → D → ℝ} {v : FiberSpace W U}

theorem chart_surjective (C : VacuumChart T v) : Function.Surjective C.read := by
  intro f
  refine ⟨Fiber.vector fun w u => f (C.e (w, u)).1 (C.e (w, u)).2 * v w u, ?_⟩
  funext a b
  simp only [VacuumChart.read, Fiber.vector, PiLp.toLp_apply, Prod.mk.eta,
    Equiv.apply_symm_apply]
  exact mul_div_cancel_right₀ _ (C.nonzero _ _)

end

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Scalar recovery of the limiting two-copy Hilbert space. -/
def Reads (Z : UniqueCFT.Transfer.Copies μ ν) (U : ℕ → Finset PlaneSite)
    (e : E →ₗᵢ[ℝ] Lp ℝ 2 μ) : Prop :=
  ∀ a : E, ∃ f : ∀ n, Pattern (U n) → Pattern (U n) → ℝ,
    Tendsto (fun n => (draw Z n (U n)).lift (f n)) atTop (𝓝 (e a))

/-- The ambient probability space, vacuum and all finite records used
by one realization. The chart and the comparison maps are derived. -/
structure Realization (P : ℕ → Pair) (ν : CriticalState) (μ : Measure α) [IsFiniteMeasure μ]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  buffer : ∀ n, Buffer (P n)
  copies : UniqueCFT.Transfer.Copies μ ν
  embed : E →ₗᵢ[ℝ] Lp ℝ 2 μ
  vacuum : E
  unit : embed vacuum =ᵐ[μ] fun _ => (1 : ℝ)
  recover : Reads copies (fun n => (buffer n).volume) embed

namespace Realization

variable (L : Realization P ν μ E)

abbrev table (n : ℕ) := (P n).restricted ν (L.buffer n).volume

abbrev model (n : ℕ) := (L.buffer n).model ν

theorem trace (n : ℕ) : (L.table n).trace = 1 :=
  Mutual.trace_finiteJoint _ _ _

def coupled : CoupledDraw L.model
    (fun n => pair (planeLaw ν) (L.buffer n).volume (L.buffer n).volume) μ L.embed where
  chart n := (L.buffer n).chart ν
  draw n := draw L.copies n (L.buffer n).volume
  recover a := by
    obtain ⟨f, hf⟩ := L.recover a
    choose u hu using fun n => chart_surjective ((L.buffer n).chart ν) (f n)
    refine ⟨u, hf.congr fun n => ?_⟩
    exact congrArg (draw L.copies n (L.buffer n).volume).lift (hu n).symm

-- The two chart labels themselves contain products of finite pattern types.
set_option synthInstance.maxSize 512

abbrev compare := L.coupled.coupling.compare

theorem strong_vacuum :
    StrongApproximation L.compare (fun n => (L.model n).vacuum) L.vacuum :=
  L.coupled.vacuum L.unit

end Realization

end UniqueCFT.StripWindow
end
