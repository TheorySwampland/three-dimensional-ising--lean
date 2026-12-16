module

public import UniqueCFT.Lattice.Strip.Window.Generator
public import UniqueCFT.Lattice.Strip.Window.Record
public import UniqueCFT.Lattice.Strip.Window.ScalarLimit

/-! Multiplication by bounded functions of the actual exterior spins.
Convergence is tested on the original two samples. It requires neither
uniform convergence over configurations nor a rate of convergence. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow

open Entropy Filter MeasureTheory
open scoped Topology
open Kosaki QFTModel.Ising3D

set_option synthInstance.maxSize 512

namespace Buffer

variable {p : Pair} (b : Buffer p)

abbrev Off := Pattern (b.volume \ p.first) × Pattern (b.volume \ p.second)

def observeOff (x : (PlaneSite → Bool) × (PlaneSite → Bool)) : b.Off :=
  (readPattern (b.volume \ p.first) x.1, readPattern (b.volume \ p.second) x.2)

def multiply (m : b.Off → ℝ) (h : ∀ w, |m w| ≤ 1) : Generator (b.Boundary × b.Extra) :=
  Generator.multiply (m ∘ b.exterior) (fun _ => h _)

end Buffer

namespace Realization

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {ν : CriticalState} {P : ℕ → Pair}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (L : Realization P ν μ E) {y : E →L[ℝ] E}

/-- A sequence of actual multipliers with an almost sure limit. -/
theorem approximates_multiply (m : ∀ n, (L.buffer n).Off → ℝ)
    (hb : ∀ n w, |m n w| ≤ 1) {g : α → ℝ}
    (hm : ∀ᵐ ω ∂μ, Tendsto
      (fun n => m n ((L.buffer n).observeOff (observations L.copies n ω))) atTop (𝓝 (g ω)))
    (hy : ∀ a, L.embed (y a) =ᵐ[μ] fun ω => g ω * L.embed a ω) :
    L.Approximates (fun n => (L.buffer n).multiply (m n) (hb n)) y := by
  refine ⟨Set.univ, dense_univ, ?_⟩
  intro a _ η hη
  obtain ⟨f, hf⟩ := L.recover a
  let F (n) (x z : L.Record n) :=
    m n ((L.buffer n).exterior (((L.coupled.chart n).e.symm (x, z)).1))
  have ht : ∀ᵐ ω ∂μ, Tendsto
      (fun n => F n ((L.coupled.draw n).left ω) ((L.coupled.draw n).right ω) * L.embed a ω)
      atTop (𝓝 (L.embed (y a) ω)) := by
    filter_upwards [hm, hy a] with ω hω h
    rw [h]
    refine (hω.mul_const _).congr fun n => ?_
    congr 2
    exact ((L.buffer n).exterior_read ν _ _).symm
  have hu := lift_mul_of_ae L.coupled.draw f F (fun n _ _ => hb n _) hf ht
  filter_upwards [Metric.tendsto_nhds.mp hf η hη, Metric.tendsto_nhds.mp hu η hη]
    with n hn hn'
  refine ⟨f n, hn, ?_⟩
  have he : Update.scalar (L.coupled.chart n) ((L.buffer n).multiply (m n) (hb n)).matrix (f n) =
      fun x z => F n x z * f n x z := by
    funext x z
    exact Update.scalar_diagonal (L.coupled.chart n) (m n ∘ (L.buffer n).exterior) (f n) x z
  rwa [he]

end Realization

end UniqueCFT.StripWindow
end
